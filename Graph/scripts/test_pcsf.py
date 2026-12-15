"""Check the Lean priority-queue executable against exhaustive PCSF optima."""
import itertools
from pathlib import Path
import random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "Papers/Graph"))
from events import example


def forest(d, edges, selected):
    reps = list(range(d))
    vertices = set()
    weight = 0
    for i in selected:
        assert 0 <= i < len(edges)
        u, v, cost = edges[i]
        a, b = reps[u], reps[v]
        if a == b:
            return None
        reps = [a if c == b else c for c in reps]
        vertices.update([u, v])
        weight += cost
    return vertices, weight


def optimum(p, edges, g):
    # Every feasible forest consists of an acyclic edge set and isolated
    # vertices. Among the latter it suffices to take the largest prizes.
    best = sum(p)
    for mask in range(1 << len(edges)):
        chosen = [i for i in range(len(edges)) if mask >> i & 1]
        result = forest(len(p), edges, chosen)
        if result is None:
            continue
        vertices, cost = result
        slots = g - (len(vertices) - len(chosen))
        if slots >= 0:
            prizes = sorted((x for i, x in enumerate(p) if i not in vertices), reverse=True)
            best = min(best, cost + sum(prizes[slots:]))
    return best


def cases():
    yield [], [], 0
    for p in itertools.product([0, 1, 4], repeat=3):
        for w in itertools.product([None, 0, 1, 5], repeat=3):
            edges = [(u,v,c) for (u,v),c in zip([(0,1),(0,2),(1,2)], w) if c is not None]
            for g in range(4):
                yield p, edges, g
    rand = random.Random(178)
    for _ in range(1500):
        d = rand.randint(1, 8)
        m = rand.randint(0, 10)
        p = [rand.randrange(21) for _ in range(d)]
        edges = [(rand.randrange(d),rand.randrange(d),rand.randrange(41)) for _ in range(m)]
        yield p, edges, rand.randrange(d+2)


def encode(case):
    p, edges, g = case
    return " ".join(map(str, (len(p), len(edges), g, *p, *itertools.chain.from_iterable(edges))))


def check(case, line, small):
    p, edges, g = case
    assert line.count("|") == 2, (line,case)
    stats, v, e = line.split("|")
    resets, extracts = map(int, stats.split())
    vs = list(map(int, v.split(","))) if v else []
    es = list(map(int, e.split(","))) if e else []
    assert len(set(vs)) == len(vs) and set(vs) <= set(range(len(p)))
    assert len(vs)-len(es) == min(g, len(p))
    vertices, cost = forest(len(p), edges, es)
    assert vertices <= set(vs)
    bits = max(((2*w).bit_length() for _,_,w in edges), default=0)
    assert resets <= bits*len(edges)
    assert extracts <= len(p) + 2*len(edges) + 3*resets
    if small:
        loss = sum(p) - sum(p[i] for i in vs)
        opt = optimum(p, edges, g)
        assert cost + 2*loss <= 2*opt, (line, cost, loss, opt)
    return resets, extracts


def test():
    tests = list(cases())
    small = len(tests)
    sizes = [2, 4, 8, 16, 32, 64]
    for n in sizes:
        _, p, edges = example(n)
        e = [(x.u, x.v, x.cost) for x in edges]
        tests.extend([(p,e,1),(p,e[::-1],1)])
    proc = subprocess.run(["lake", "env", "lean", "--run", "scripts/RunPCSF.lean"],
                          cwd=ROOT, text=True, input="".join(encode(x)+"\n" for x in tests),
                          stdout=subprocess.PIPE, check=True)
    lines = proc.stdout.splitlines()
    assert len(lines) == len(tests), (len(lines),len(tests),lines[:2])
    for i, (case,line) in enumerate(zip(tests,lines)):
        try:
            resets, extracts = check(case,line,i < small)
        except Exception:
            print(f"Failure on input {i}",encode(case)[:500],line[:200])
            raise
        if i >= small:
            print(f"n={sizes[(i-small)//2]} reverse={bool((i-small)%2)} "
                  f"all_stale={resets} outer_extractions={extracts}")
    print(f"Passed {small} comparisons to exhaustive optima and {len(tests)-small} scaling cases.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Tests require Python assertions")
    test()
