"""Exact event replay for Algorithm 6, through the end of growth.

No queues. Scan all edges to select the next event. Arithmetic is in
half time units so the numerical run can be independently checked.
"""
from collections import Counter
from dataclasses import dataclass
import argparse


@dataclass
class Edge:
    u: int
    v: int
    cost: int
    cross: bool


def example(n):
    assert n > 0
    h = 8 * n + 8
    prize = [2] * n + [h + 2] * n
    edges = [Edge(i, n+j, 2*h, True) for i in range(n) for j in range(n)]
    for j in range(n):
        t = h + 4 + 4*j
        base = 2 + 2*(j//2) + (j % 2)*h
        for i in range(n):
            edges.append(Edge(i + (j % 2)*n, len(prize), t+base, False))
            prize.append(t+2)
    # Keep at least two clusters active until the final burst ends.
    edges.append(Edge(0, len(prize), 10*h, False))
    prize.append(4*h)
    return h, prize, edges


def replay(n, rounded=False, reverse=False):
    h, prizes, edges = example(n)
    if reverse:
        edges.reverse()
    d = len(prizes)
    parent = list(range(d))
    budget = [2*p for p in prizes]
    growth = [0]*d
    target = [[e.cost, e.cost] for e in edges]
    clock = merged = stale = 0
    bursts, wakes = Counter(), Counter()
    while sum(b > 0 for b in budget) > 1:
        active = [budget[root] > 0 for root in parent]
        delay = min(b for b in budget if b > 0)
        due = []
        for i, e in enumerate(edges):
            if parent[e.u] == parent[e.v]:
                continue
            remaining = 2*e.cost-growth[e.u]-growth[e.v]
            assert remaining >= 0
            for j, v in enumerate((e.u, e.v)):
                if active[v]:
                    wait = target[i][j]-growth[v]
                    assert wait >= 0
                    if wait < delay:
                        delay, due = wait, [i]
                    elif wait == delay:
                        due.append(i)
        clock += delay
        growth = [x + delay*a for x, a in zip(growth, active)]
        budget = [max(0, b-delay) for b in budget]
        # Expirations take precedence over edge parts. At a common time,
        # recheck the two roots on each event, then rescan for new wake-ups.
        for i in dict.fromkeys(due):
            e = edges[i]
            u, v = e.u, e.v
            a, b = parent[u], parent[v]
            if a == b:
                continue
            if not rounded and not ((budget[a] and target[i][0] == growth[u]) or
                                    (budget[b] and target[i][1] == growth[v])):
                continue
            # For rounded alarms, process due notifications even when a
            # simultaneous deactivation has just put the endpoint to sleep.
            r = 2*e.cost - growth[u] - growth[v]
            assert r >= 0
            if r == 0 and not (budget[a] or budget[b]):
                target[i] = [growth[u], growth[v]]
                continue
            if r == 0:
                assert not e.cross and clock % 2 == 0
                if min(budget[a], budget[b]) == 0:
                    wakes[clock//2] += 1
                parent = [a if p == b else p for p in parent]
                budget[a] += budget[b]
                budget[b] = 0
                merged += 1
                continue
            stale += 1
            if e.cross:
                bursts[clock//2, r//2] += 1
                assert clock % 2 == r % 2 == 0
            if rounded:
                x = y = (r+1)//2
            elif budget[a] and budget[b]:
                assert r % 2 == 0
                x = y = r//2
            elif budget[a]:
                x, y = r, 0
            else:
                x, y = 0, r
            target[i] = [growth[u]+x, growth[v]+y]
        if not delay and not due:
            raise RuntimeError("No event at current time")
    assert wakes == Counter({h+4+4*j: n for j in range(n)})
    assert merged == n*n
    if not rounded:
        expected = Counter({(h+4+4*j, h-4-2*j): n*n for j in range(n)})
        expected[h, h-2] = n*n
        assert bursts == expected, (expected, bursts)
    return d, len(edges), sum(bursts.values()), stale, merged


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("sizes", type=int, nargs="*", default=[2,4,8,16,32])
    args = parser.parse_args()
    print("n vertices edges original_cross rounded_cross original_stale rounded_stale merges")
    for n in args.sizes:
        v, m, x, s, k = replay(n)
        assert replay(n, reverse=True)[:3] == (v, m, x)
        _, _, y, t, _ = replay(n, rounded=True)
        print(n, v, m, x, y, s, t, k)
