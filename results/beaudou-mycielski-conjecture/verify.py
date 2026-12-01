"""Check the two independent graph constructions, the metric, and ordered witnesses."""
from collections import deque
from itertools import product
import sys

def bfs(adj, source):
    dist = [-1] * len(adj)
    dist[source] = 0
    queue = deque([source])
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if dist[v] < 0:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist

def check(k):
    m = 2*k + 1
    apex = k*m
    groups = [set() for _ in range(apex+1)]
    def join(x,y):
        groups[x].add(y)
        groups[y].add(x)
    # Published labels: layer zero is the bottom cycle.
    for c in range(m):
        join(c,(c+1)%m)
        for h in range(1,k):
            for sign in (-1,1):
                join(h*m+c,(h-1)*m+(c+sign)%m)
        join(apex,(k-1)*m+c)
    full = (1<<m)-1
    reps = [None]*(apex+1)
    reps[apex] = 0
    for t in range(1,k+1):
        for u in range(m):
            reps[(k-t)*m+(2*u+t)%m] = sum(1<<((u+s)%m) for s in range(t))
    assert len(set(reps))==len(groups) and None not in reps
    target_dist = [bfs(groups,x) for x in range(apex+1)]
    lift = reps+[full^a for a in reps]
    lookup = {a:i for i,a in enumerate(lift)}
    cover = [[lookup[b] for j in range(m) if (b:=a^(1<<j)) in lookup] for a in lift]
    for i,nbr in enumerate(cover):
        assert {v%(apex+1) for v in nbr} == groups[i%(apex+1)]
        assert len(nbr)==len(groups[i%(apex+1)])
    rotation = [(x//m)*m+(x%m+1)%m if x<apex else x for x in range(apex+1)]
    assert all({rotation[y] for y in nb} == groups[rotation[x]] for x,nb in enumerate(groups))
    assert max(max(row) for row in target_dist)==k
    for x in range(len(reps)):
        hamming = [(reps[x]^a).bit_count() for a in reps]
        assert target_dist[x] == [min(b,m-b) for b in hamming]
    parity_graph = [[v+len(reps) for v in nb] for nb in groups]+[list(nb) for nb in groups]
    centers = [h*m for h in range(k)]+[apex]
    odd_girth = min(bfs(parity_graph,x)[x+len(reps)] for x in centers)
    assert odd_girth==m
    for x in centers:
        assert bfs(cover,x)==[(reps[x]^v).bit_count() for v in lift]
    def good(p,q,r):
        if (p+q+r)%2:
            return p+q+r>=m
        return max(p,q,r)*2<=p+q+r
    # Independently test Proposition 13 against the eight cycles in its gadget.
    ordered = {p:[] for p in range(1,k+1)}
    for p,q,r in product(range(1,k+1),repeat=3):
        gadget_odd = [m]+[a+b+c for a,b,c in product((p,m-p),(q,m-q),(r,m-r))
                          if (a+b+c)%2]
        assert good(p,q,r)==(min(gadget_odd)==m)
        if good(p,q,r):
            ordered[p].append((q,r))
    spheres = [[sum(1<<z for z,h in enumerate(row) if h==q) for q in range(k+1)]
               for row in target_dist]
    obligations = 0
    for x in centers:
        for y,p in enumerate(target_dist[x]):
            if p:
                for q,r in ordered[p]:
                    assert spheres[x][q] & spheres[y][r]
                obligations += len(ordered[p])
    return len(groups),sum(map(len,groups))//2,obligations

if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 16
    if n<1 or not __debug__: raise ValueError('positive range and normal Python required')
    for k in range(1,n+1):
        print('k=%d V=%d E=%d ordered checks=%d'%(k,*check(k)),flush=True)
