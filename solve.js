// Faster drop-in for makefun-diff 1.0.0: returns exactly makefun-diff's patch for every input.
// The decisions mirror makefun-diff's rule one for one: common prefix, then common suffix of
// the rest; between them Myers's greedy search from the first lines, on each diagonal the path
// reaching furthest into the old text, the deletion on a tie, no move past either text's end,
// no edge pruning, snakes followed as far as they go, and the first path to reach both ends is
// the script. The speed comes from the representation: lines are interned to integer ids, and
// the search's rows live in two flat triangular Int32Array arenas (row d holds diagonals
// -d..d step 2; cell j = (k + d) / 2 sits at offset d(d+1)/2 + j), storing oldPos + 2 so a
// zero-filled cell reads as "no path". The winning path is backtracked from the stored rows
// instead of being rebuilt from per-cell path objects the way the reference builds it.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;
const OPCHAR = ['=', '-', '+'];

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(parts[i] + '\n');
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
}

/**
 * The edit runs of the middle slices aIds[o0..o1) into bIds[p0..p1), as flat [kind, count]
 * pairs in order. Mirrors makefun-diff's editRuns exactly; positions are slice-relative,
 * oldPos the last old line consumed (-1 for none), a cell stored as oldPos + 2 (0 = no path).
 */
function editRuns(aIds, o0, o1, bIds, p0, p1) {
  const oldLen = o1 - o0;
  const newLen = p1 - p0;

  let cap = 4096;
  let post = new Int32Array((cap * (cap + 1)) / 2);
  let pre = new Int32Array((cap * (cap + 1)) / 2);

  // d = 0: the initial path at oldPos -1, extended along its snake.
  {
    let oldPos = -1;
    let newPos = -1;
    while (oldPos + 1 < oldLen && newPos + 1 < newLen && aIds[o0 + oldPos + 1] === bIds[p0 + newPos + 1]) {
      oldPos++;
      newPos++;
    }
    post[0] = oldPos + 2;
    pre[0] = 1; // -1 + 2
    if (oldPos + 1 >= oldLen && newPos + 1 >= newLen) return backtrack(post, pre, 0, 0, oldLen, newLen);
  }

  const maxEdit = oldLen + newLen;
  for (let d = 1; d <= maxEdit; d++) {
    if (d >= cap) {
      // Grow both arenas, preserving the triangular rows written so far.
      let c = cap;
      while (c <= d) c *= 2;
      const nPost = new Int32Array((c * (c + 1)) / 2);
      const nPre = new Int32Array((c * (c + 1)) / 2);
      for (let r = 0; r <= d - 1; r++) {
        const from = (r * (r + 1)) / 2;
        nPost.set(post.subarray(from, from + r + 1), from);
        nPre.set(pre.subarray(from, from + r + 1), from);
      }
      post = nPost;
      pre = nPre;
      cap = c;
    }
    const prevBase = ((d - 1) * d) / 2;
    const curBase = (d * (d + 1)) / 2;
    // j = 0 (k = -d): only an insertion, from row d - 1's cell j = 0.
    {
      const addPos = post[prevBase];
      if (addPos !== 0 && addPos - 2 + d < newLen) {
        let x = addPos - 2;
        const ps = x;
        let y = x + d;
        while (x + 1 < oldLen && y + 1 < newLen && aIds[o0 + x + 1] === bIds[p0 + y + 1]) { x++; y++; }
        post[curBase] = x + 2;
        pre[curBase] = ps + 2;
        if (x + 1 >= oldLen && y + 1 >= newLen) return backtrack(post, pre, d, -d, oldLen, newLen);
      }
    }
    // j = 1..d-1 (k = 2j - d): deletion from prev cell j - 1, insertion from prev cell j.
    for (let j = 1; j < d; j++) {
      const k = 2 * j - d;
      const remPos = post[prevBase + j - 1];
      const addPos = post[prevBase + j];
      const canRemove = remPos !== 0 && remPos - 1 < oldLen;
      const canAdd = addPos !== 0 && addPos - 2 - k < newLen;
      if (!canRemove && !canAdd) continue;
      const byDeletion = canRemove ? remPos - 1 : -2;
      const byInsertion = canAdd ? addPos - 2 : -2;
      let x = byDeletion >= byInsertion ? remPos - 1 : addPos - 2;
      const ps = x;
      let y = x - k;
      while (x + 1 < oldLen && y + 1 < newLen && aIds[o0 + x + 1] === bIds[p0 + y + 1]) { x++; y++; }
      post[curBase + j] = x + 2;
      pre[curBase + j] = ps + 2;
      if (x + 1 >= oldLen && y + 1 >= newLen) return backtrack(post, pre, d, k, oldLen, newLen);
    }
    // j = d (k = d): only a deletion, from row d - 1's cell j = d - 1.
    {
      const remPos = post[prevBase + d - 1];
      if (remPos !== 0 && remPos - 1 < oldLen) {
        let x = remPos - 1;
        const ps = x;
        let y = x - d;
        while (x + 1 < oldLen && y + 1 < newLen && aIds[o0 + x + 1] === bIds[p0 + y + 1]) { x++; y++; }
        post[curBase + d] = x + 2;
        pre[curBase + d] = ps + 2;
        if (x + 1 >= oldLen && y + 1 >= newLen) return backtrack(post, pre, d, d, oldLen, newLen);
      }
    }
  }
  throw new Error('makefun-diff: the search ended without reaching both ends');
}

/** Walk the stored rows back from (dEnd, kEnd), emitting the runs in forward order. */
function backtrack(post, pre, dEnd, kEnd, oldLen, newLen) {
  const rev = []; // [kind, count] pairs in reverse order
  let d = dEnd;
  let k = kEnd;
  while (d > 0) {
    const base = (d * (d + 1)) / 2;
    const j = (k + d) / 2;
    const xPost = post[base + j] - 2;
    const xPre = pre[base + j] - 2;
    const snake = xPost - xPre;
    if (snake > 0) rev.push(KEEP, snake);
    const prevBase = ((d - 1) * d) / 2;
    let remPos = 0;
    let addPos = 0;
    if (j >= 1) remPos = post[prevBase + j - 1];
    if (j <= d - 1) addPos = post[prevBase + j];
    const canRemove = remPos !== 0 && remPos - 1 < oldLen;
    const canAdd = addPos !== 0 && addPos - 2 - k < newLen;
    const byDeletion = canRemove ? remPos - 1 : -2;
    const byInsertion = canAdd ? addPos - 2 : -2;
    if (byDeletion >= byInsertion) {
      rev.push(DELETE, 1);
      k = k - 1;
    } else {
      rev.push(INSERT, 1);
      k = k + 1;
    }
    d--;
  }
  const firstSnake = post[0] - 1;
  if (firstSnake > 0) rev.push(KEEP, firstSnake);
  // Reverse into forward order, merging neighbouring runs of one kind.
  const runs = [];
  for (let i = rev.length - 2; i >= 0; i -= 2) {
    const kind = rev[i];
    const count = rev[i + 1];
    const lastIdx = runs.length - 2;
    if (lastIdx >= 0 && runs[lastIdx] === kind) runs[lastIdx + 1] += count;
    else runs.push(kind, count);
  }
  return runs;
}

/**
 * A line as the patch writes it: its op and the line; only a text's own last line can lack
 * its newline, and it is written with one and followed by a line "%".
 */
function written(op, line, idx, len) {
  if (idx === len - 1 && !line.endsWith('\n')) return op + line + '\n%\n';
  return op + line;
}

/** makefun-diff 1.0.0's answer for one case's input { old, new }. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;

  // Intern every line to an integer id (one map for both texts, so equal lines share an id).
  const ids = new Map();
  let nextId = 0;
  const aIds = new Int32Array(n);
  const bIds = new Int32Array(m);
  for (let i = 0; i < n; i++) {
    const line = a[i];
    let id = ids.get(line);
    if (id === undefined) { id = nextId++; ids.set(line, id); }
    aIds[i] = id;
  }
  for (let i = 0; i < m; i++) {
    const line = b[i];
    let id = ids.get(line);
    if (id === undefined) { id = nextId++; ids.set(line, id); }
    bIds[i] = id;
  }

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && aIds[prefix] === bIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && aIds[n - 1 - suffix] === bIds[m - 1 - suffix]) suffix++;

  const runs = [];
  if (prefix > 0) runs.push(KEEP, prefix);
  const mid = editRuns(aIds, prefix, n - suffix, bIds, prefix, m - suffix);
  for (let i = 0; i < mid.length; i++) runs.push(mid[i]);
  if (suffix > 0) runs.push(KEEP, suffix);

  // The change runs: each a stretch of deletions and insertions between two kept lines.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < runs.length; i += 2) {
    const kind = runs[i];
    const count = runs[i + 1];
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    let c = changes.length > 0 ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DELETE) {
      c.dels += count;
      o += count;
      deleted += count;
    } else {
      c.ins += count;
      p += count;
      inserted += count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks.length > 0 ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined && h.length > 0 ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written(OPCHAR[KEEP], a[at], at, n));
      for (let i = 0; i < c.dels; i++) out.push(written(OPCHAR[DELETE], a[c.o + i], c.o + i, n));
      for (let i = 0; i < c.ins; i++) out.push(written(OPCHAR[INSERT], b[c.p + i], c.p + i, m));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(OPCHAR[KEEP], a[at], at, n));
  }
  return out.join('');
}
