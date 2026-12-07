"""Finite checks for Exact Counting Constraint Satisfaction Problems in Prime-Field Rank Logic.

Run with Python 3.8 or later. The report contains deterministic mathematical
outputs. Every comparison uses exact arithmetic and the standard library.
"""

import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod
from pathlib import Path
from random import Random


def field_rank(columns, p):
    basis = {}
    for column in columns:
        v = [a % p for a in column]
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in basis:
                inverse = pow(v[i], p - 2, p)
                basis[i] = [a * inverse % p for a in v]
                break
            scale = v[i]
            v = [(a - scale * b) % p for a, b in zip(v, basis[i])]
    return len(basis)


def dense_columns(matrix, n, p, s):
    """Monomial tuples here enumerate multisets once; their ordering is immaterial."""
    m = len(matrix)
    d, modulus = p ** (s - 1), p**s
    monomials = [()] + [
        a for k in range(1, d + 1) for a in combinations_with_replacement(range(m), k)
    ]
    rows = monomials[1:]
    index = {a: i for i, a in enumerate(rows)}

    def coefficients(vector):
        result = []
        for a in rows:
            value = 1
            for i in set(a):
                multiplicity = a.count(i)
                digit = vector[i] % modulus
                value *= comb(digit, multiplicity) if multiplicity <= digit else 0
            result.append(value % p)
        return result

    columns = []
    for j in range(n):
        coeff = coefficients([row[j] for row in matrix])
        for b in monomials:
            if len(b) >= d:
                break
            column = [0] * len(rows)
            for a, v in zip(rows, coeff):
                if v and len(a) + len(b) <= d:
                    column[index[tuple(sorted(a + b))]] = v
            columns.append(column)
    top = [[int(a == (i,) * d) for a in rows] for i in range(m)]
    return columns, top, coefficients


def apply(matrix, x, q):
    return tuple(sum(a * b for a, b in zip(row, x)) % q for row in matrix)


def check_ring_matrix(matrix, n, p, e, rng):
    m, exponent = len(matrix), 0
    for s in range(1, e + 1):
        q = p**s
        columns, top, coefficients = dense_columns(matrix, n, p, s)
        r = field_rank(columns, p)
        delta = field_rank(columns + top, p) - r
        fibres, residues = {}, set()
        for x in product(range(q), repeat=n):
            b = apply(matrix, x, q)
            fibres[b] = fibres.get(b, 0) + 1
            if not any(b):
                residues.add(tuple(t % p for t in x))
        dimension = n - m + delta
        exponent += dimension
        assert len(residues) == p**dimension
        assert fibres[(0,) * m] == p**exponent
        rhs_list = (
            list(product(range(q), repeat=m))
            if m <= 2 and q <= 4
            else [(0,) * m, tuple(rng.randrange(q) for _ in range(m))]
        )
        for b in rhs_list:
            feasible = field_rank(columns + [coefficients(b)], p) == r
            assert fibres.get(b, 0) == (p**exponent if feasible else 0)

        if q == 4:
            dual = {
                w
                for w in product(range(2), repeat=n)
                if all(sum(a * b for a, b in zip(w, x)) % 2 == 0 for x in residues)
            }
            transpose = [tuple(row[i] for row in matrix) for i in range(n)]
            binary_rows = list(product(range(2), repeat=m))
            row_space = {apply(transpose, v, 2) for v in binary_rows}
            predicted = set()
            for v in binary_rows:
                z = apply(transpose, v, 4)
                if all(a % 2 == 0 for a in z):
                    predicted.update(
                        tuple((a // 2 + b) % 2 for a, b in zip(z, w)) for w in row_space
                    )
            assert dual == predicted


def prime_power_cases():
    rng = Random(47)
    cases = 0
    for values in product(range(4), repeat=4):
        check_ring_matrix([values[:2], values[2:]], 2, 2, 2, rng)
        cases += 1
    for p, e in [(2, 2), (2, 3), (3, 2), (5, 1)]:
        for m, n in [(0, 0), (0, 2), (2, 0), (3, 2), (2, 3), (1, 3), (3, 1)]:
            for _ in range(4):
                a = [[rng.randrange(p**e) for _ in range(n)] for _ in range(m)]
                check_ring_matrix(a, n, p, e, rng)
                cases += 1
    a = [[1, 1, 1]]
    x, y = (1, 1, 0), (1, 0, 1)
    carry = lambda v: apply(a, v, 4)[0] // 2
    assert carry(tuple(i ^ j for i, j in zip(x, y))) != carry(x) ^ carry(y)
    return cases


class Group:
    def __init__(self, elements, multiply, identity):
        self.g = set(elements)
        self.mul = multiply
        self.one = identity
        self.inv = {
            x: next(y for y in self.g if multiply(x, y) == identity) for x in self.g
        }

    def conjugate(self, a, x):
        return self.mul(self.mul(a, x), self.inv[a])


def perm_group(n, even):
    identity = tuple(range(n))
    elements = [
        x
        for x in permutations(identity)
        if not even
        or sum(x[i] > x[j] for i in range(n) for j in range(i + 1, n)) % 2 == 0
    ]
    return Group(elements, lambda x, y: tuple(x[i] for i in y), identity)


def sl2(p):
    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return tuple(
            t % p for t in (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)
        )

    return Group(
        [
            x
            for x in product(range(p), repeat=4)
            if (x[0] * x[3] - x[1] * x[2]) % p == 1
        ],
        mul,
        (1, 0, 0, 1),
    )


def quotient_charts(G, lower, upper):
    """Choose labels inside one fixed small group, never on the input variables."""
    representative = {x: min(G.mul(x, k) for k in lower) for x in upper}
    labels = set(representative.values())
    unit = representative[G.one]
    qmul = lambda x, y: representative[G.mul(x, y)]
    return representative, labels, unit, qmul


def vector_labels(labels, unit, mul, p):
    coords = {unit: ()}
    while len(coords) < len(labels):
        generator = min(labels - coords.keys())
        result = {}
        for x, v in coords.items():
            element = x
            for i in range(p):
                result[element] = v + (i,)
                element = mul(element, generator)
            assert element == x
        assert len(result) == p * len(coords)
        coords = result
    return coords


def simple_parameters(image, size):
    visible = [i for i in range(3) if len({x[i] for x in image}) > 1]
    classes = set()
    for i in visible:
        assert len({x[i] for x in image}) == size
        classes.add(
            tuple(j for j in visible if len({(x[i], x[j]) for x in image}) == size)
        )
    return len(classes)


def group_layers(name, G, chain, factor_primes, fibre):
    # x and y agree modulo fibre, z is an inner conjugate of x.
    a, b, t = sorted(G.g)[1:4]
    twists = {x: G.conjugate(t, x) for x in G.g}
    support = {
        (x, y, twists[x]) for x in G.g for y in G.g if G.mul(G.inv[x], y) in fibre
    }
    coset = {(G.mul(a, x), G.mul(b, y), z) for x, y, z in support}
    feasible = {
        (u, v, twists[G.mul(G.inv[a], u)])
        for u in G.g
        for v in G.g
        if G.mul(G.inv[G.mul(G.inv[a], u)], G.mul(G.inv[b], v)) in fibre
    }
    assert coset == feasible and len(support) == len(G.g) * len(fibre)
    assert not any(u == a and z != G.one for u, v, z in coset)  # contradictory pins

    sizes = []
    for lower, upper, p in zip(chain, chain[1:], factor_primes):
        reps, labels, unit, mul = quotient_charts(G, lower, upper)
        image = {
            tuple(reps[v] for v in x) for x in support if all(v in upper for v in x)
        }
        if p:
            coords = vector_labels(labels, unit, mul, p)
            vectors = [sum((coords[v] for v in row), ()) for row in image]
            size = p ** field_rank(vectors, p)
        else:
            size = len(labels) ** simple_parameters(image, len(labels))
        assert size == len(image)
        sizes.append(size)
    assert prod(sizes) == len(coset)
    return {"name": name, "layer_orders": sizes, "solutions": len(coset)}


def equivalence_graphs(blocks):
    labels = tuple(i for i, b in enumerate(blocks) for _ in range(b))
    domain = tuple(range(len(labels)))
    anchors = [labels.index(i) for i in range(len(blocks))]

    def maltsev(x, y, z):
        if x == y:
            return z
        if y == z:
            return x
        b = labels[x] if labels[y] == labels[z] else labels[z]
        return anchors[b]

    for x, y in product(domain, repeat=2):
        assert maltsev(x, y, y) == maltsev(y, y, x) == x
    block_operation = {}
    for t in product(domain, repeat=3):
        key = tuple(labels[v] for v in t)
        result = labels[maltsev(*t)]
        assert block_operation.setdefault(key, result) == result

    edges = list(combinations(range(4), 2))
    assignments = list(product(domain, repeat=4))
    for mask in range(1 << len(edges)):
        chosen = [e for i, e in enumerate(edges) if mask & (1 << i)]
        pieces = [{i} for i in range(4)]
        for i, j in chosen:
            left = next(c for c in pieces if i in c)
            right = next(c for c in pieces if j in c)
            if left != right:
                pieces.remove(right)
                left.update(right)
        exact = sum(
            all(labels[a[i]] == labels[a[j]] for i, j in chosen) for a in assignments
        )
        assert exact == prod(sum(b ** len(c) for b in blocks) for c in pieces)
    return 1 << len(edges)


def check_independent_encoding():
    # Count independent sets in the blow-up by their support (a small
    # inclusion/exclusion calculation gives an independent second value).
    n = 4
    all_edges = list(combinations(range(n), 2))
    base = 2 ** (n + 1) - 1
    for mask in range(64):
        edges = [e for i, e in enumerate(all_edges) if mask & (1 << i)]
        counts = [0] * (n + 1)
        for bits in product(range(2), repeat=n):
            if all(not (bits[i] and bits[j]) for i, j in edges):
                counts[sum(bits)] += 1
        # On the two visible matrix states of Dyer--Richerby Lemma 30,
        # the relation has two private completions of (0,0)
        # and one of every other pair. Five independent private copies
        # per edge put the independent-set count in the bottom digit.
        partition = sum(
            32 ** sum(bits[i] == bits[j] == 0 for i, j in edges)
            for bits in product(range(2), repeat=n)
        )
        assert partition % 32 == sum(counts)
        value = 0
        for size in range(len(edges) + 1):
            for forced in combinations(edges, size):
                vertices = {v for edge in forced for v in edge}
                value += (
                    (-1) ** size
                    * base ** len(vertices)
                    * (base + 1) ** (n - len(vertices))
                )
        assert [value // (base**j) % base for j in range(n + 1)] == counts


def boolean_ternaries():
    triples = list(product(range(2), repeat=3))
    actions = []
    for a, b in product(range(2), repeat=2):

        def op(x, y, z):
            if y == z:
                return x
            if x == y:
                return z
            return a if x == 0 else b

        table = []
        for x, y, z in product(triples, repeat=3):
            u, v, w = (op(i, j, k) for i, j, k in zip(x, y, z))
            table.append(4 * u + 2 * v + w)
        actions.append((table, (a, b)))
    for mask in range(256):
        members = [i for i in range(8) if mask & (1 << i)]
        indices = [64 * i + 8 * j + h for i, j, h in product(members, repeat=3)]
        closure = {
            ab for table, ab in actions if all(mask & (1 << table[k]) for k in indices)
        }
        # XOR sends (0,1,0) to 1 and (1,0,1) to 0.
        assert bool(closure) == ((1, 0) in closure)
    return 1 << len(triples)


def common_refinement():
    # Affine quotient; the unequal equivalence blocks below it are relabelled
    # by swapping bottom labels 0 and 2 above quotient label 1.
    fibres = {}
    for q in product(range(2), repeat=3):
        if sum(q) % 2:
            continue

        def decoded(i, a):
            return 2 - a if q[i] else a

        fibres[q] = {
            t
            for t in product(range(3), repeat=3)
            if len({decoded(i, a) == 0 for i, a in enumerate(t)}) == 1
        }
    assert len({frozenset(f) for f in fibres.values()}) > 1
    for size in range(4):
        for scope in combinations(range(3), size):
            counts = {
                len({tuple(t[i] for i in scope) for t in f}) for f in fibres.values()
            }
            expected = 1 + 2**size if size else 1
            assert counts == {expected}


def vandermonde_function(nodes, f):
    """Coefficients of a polynomial agreeing with f on distinct nodes."""
    coeff = [Fraction(0)] * len(nodes)
    for x in nodes:
        if not f[x]:
            continue
        term = [Fraction(f[x])]
        for y in nodes:
            if x == y:
                continue
            nxt = [0] * (len(term) + 1)
            for k, c in enumerate(term):
                nxt[k] -= c * y / (x - y)
                nxt[k + 1] += c / (x - y)
            term = nxt
        coeff = [a + b for a, b in zip(coeff, term)]
    return coeff


def extract_face():
    # Rows 0,1,2 form an exposed edge, with row 1 in its interior.
    base = [[1, 1, 1], [1, 2, 2], [1, 4, 4], [1, 1, 2]]
    C = [
        [(i + 1) * (j + 2) * a for j, a in enumerate(row)] for i, row in enumerate(base)
    ]
    good_rows = range(3)
    for mask in range(16):
        edges = [divmod(i, 2) for i in range(4) if mask & (1 << i)]
        hist = Counter()
        for rows in product(range(4), repeat=2):
            tests = tuple(prod(C[i][j] for i in rows) for j in range(3))
            for cols in product(range(3), repeat=2):
                u = prod(C[rows[x]][cols[y]] for x, y in edges)
                v = prod(C[rows[x]][0] for x, y in edges)
                w = prod(C[0][cols[y]] for x, y in edges)
                hist[tests, u, v, w] += 1
        exposed = {
            tuple(prod(C[i][j] for i in t) for j in range(3))
            for t in product(good_rows, repeat=2)
        }
        result = sum(
            h
            for (tests, u, v, w), h in hist.items()
            if tests in exposed and u * C[0][0] ** len(edges) == v * w
        )
        weighted = sum(
            2 ** sum(a + b)
            for a in product(range(2), repeat=2)
            for b in product(range(2), repeat=2)
            if all(not (a[x] and b[y]) for x, y in edges)
        )
        assert result == weighted


def recover_grid():
    values = {(2, 2): 3, (1, 2): 4, (2, 3): 5, (1, 3): 7}
    rows, cols = [1, 2], [2, 3]
    # Queries use positive powers; divide by the node to absorb the offset.
    for u, v in values:
        a = vandermonde_function(rows, {x: Fraction(x == u, x) for x in rows})
        b = vandermonde_function(cols, {x: Fraction(x == v, x) for x in cols})
        reconstructed = sum(
            c * d * sum(n * x**i * y**j for (x, y), n in values.items())
            for i, c in enumerate(a, 1)
            for j, d in enumerate(b, 1)
        )
        assert reconstructed == values[u, v]
    # An existential relation with 0,1,2 witnesses. Constant-one recovery
    # on its positive weight spectrum counts projections exactly once.
    products = [0, 1, 2, 2, 4, 0]
    nodes = [1, 2, 4]
    c = vandermonde_function(nodes, {x: Fraction(1, x) for x in nodes})
    assert sum(a * sum(v**k for v in products) for k, a in enumerate(c, 1)) == 4


def subdivision():
    edges = list(combinations(range(4), 2))
    for mask in range(64):
        chosen = [e for i, e in enumerate(edges) if mask & (1 << i)]
        edge_counts = [
            sum(bits[i] and bits[j] for i, j in chosen)
            for bits in product(range(2), repeat=4)
        ]
        assert sum(32**k for k in edge_counts) % 32 == edge_counts.count(0)
    # Recover ordinary BIS from two positive rational activities by twins.
    edges = [(0, 0), (0, 1), (1, 1)]
    supports = [
        (sum(a), sum(b))
        for a in product(range(2), repeat=2)
        for b in product(range(2), repeat=2)
        if all(not (a[i] and b[j]) for i, j in edges)
    ]

    def coeff(activity):
        nodes = [(1 + activity) ** k - 1 for k in range(1, 4)]
        weights = []
        for val in nodes:
            c = vandermonde_function(nodes, {x: int(x == val) for x in nodes})
            weights.append(sum(c))  # evaluate the cardinal polynomial at 1
        return zip(nodes, weights)

    av = list(coeff(Fraction(2, 3)))
    bv = list(coeff(Fraction(3, 2)))
    assert sum(
        u * v * sum(x**i * y**j for i, j in supports) for x, u in av for y, v in bv
    ) == len(supports)


def multiply(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def boundary_cases():
    # Two components of positive size, a zero row and a zero column.
    m = [[1, 1, 0, 0], [0, 1, 0, 0], [0, 0, 3, 0], [0, 0, 0, 0]]
    gram = multiply(m, list(zip(*m)))
    c = multiply(multiply(gram, gram), multiply(gram, gram))
    assert all(c[i][j] > 0 for i, j in product(range(2), repeat=2))
    assert c[0][0] * c[1][1] > c[0][1] * c[1][0]
    assert not any(c[i][j] for i in range(2) for j in (2, 3))
    assert not any(c[3]) and c[2][2] > 0
    # Two copies of one normalized endpoint (different row scales), one
    # interior state, and the other endpoint of a one-dimensional hull.
    segment = [(1, 1), (3, 3), (1, 2), (2, 8)]
    admitted = [
        (i, j)
        for i, row in enumerate(segment)
        for j in range(2)
        if row[j] * segment[0][0] == row[0] * segment[0][j]
    ]
    assert len(admitted) == 6 and {i for i, j in admitted if j == 1} == {0, 1}
    # With a=0 the normalized row difference has its minimum at b=0.
    for nleft, nright in product(range(3), repeat=2):
        edges = list(product(range(nleft), range(nright)))
        for mask in range(1 << len(edges)):
            chosen = [e for h, e in enumerate(edges) if mask & (1 << h)]
            count = 0
            for spin in product(range(4), repeat=nleft + nright):
                left, right = spin[:nleft], spin[nleft:]
                if not all(prod(c[i][j] for i in left) for j in range(2)):
                    continue
                if not prod(c[0][j] for j in right):
                    continue
                u = prod(c[left[x]][right[y]] for x, y in chosen)
                v = prod(c[left[x]][0] for x, _ in chosen)
                w = prod(c[0][right[y]] for _, y in chosen)
                count += u * c[0][0] ** len(chosen) == v * w
            expected = sum(
                all(not (bits[x] and bits[nleft + y]) for x, y in chosen)
                for bits in product(range(2), repeat=nleft + nright)
            )
            assert count == expected

    # Inclusion-exclusion on collisions of a copy in a two-point pure set.
    # The first two independent source vertices are pinned to the same label.
    hom, collisions = 0, 0
    for i, j, free in product(range(2), repeat=3):
        hom += 1
        collisions += i == j
    assert (hom - collisions) // 2 == 2
    for p in (2, 3, 5):
        mat = [[1, 0], [0, 1]]
        assert field_rank(mat, p) == field_rank([[a, a, b, b] for a, b in mat * 2], p)
    # Repeated positions, a contradictory copy, and unused variables in
    # the transfer from ternary rows to a conflict graph.
    for rows in ((), ((0, 0, 1, 1),), ((0, 0, 1, 0), (0, 0, 1, 1))):
        alternatives = []
        for i, j, k, rhs in rows:
            scope = sorted({i, j, k})
            choices = [
                dict(zip(scope, a)) for a in product(range(2), repeat=len(scope))
            ]
            alternatives.append([t for t in choices if (t[i] + t[j] - t[k]) % 2 == rhs])
        independent = any(
            all(
                all(s[x] == t[x] for x in s.keys() & t.keys())
                for s, t in combinations(selection, 2)
            )
            for selection in product(*alternatives)
        )
        feasible = any(
            all((a[i] + a[j] - a[k]) % 2 == rhs for i, j, k, rhs in rows)
            for a in product(range(2), repeat=3)
        )
        assert independent == feasible


def normal_lattice(group):
    unseen = set(group.g) - {group.one}
    classes = []
    while unseen:
        a = min(unseen)
        orbit = {group.conjugate(g, a) for g in group.g}
        classes.append(orbit)
        unseen -= orbit
    normal = []
    for flags in product((False, True), repeat=len(classes)):
        candidate = {group.one}.union(*(c for flag, c in zip(flags, classes) if flag))
        if len(group.g) % len(candidate) == 0 and all(
            group.mul(a, b) in candidate for a, b in product(candidate, repeat=2)
        ):
            normal.append(frozenset(candidate))
    return normal


def check_transpositions(name, g):
    normal = normal_lattice(g)
    comm = {
        (a, b): g.mul(g.conjugate(a, b), g.inv[b]) for a, b in product(g.g, repeat=2)
    }
    join = lambda a, b: frozenset(g.mul(x, y) for x, y in product(a, b))
    centralizer = {
        (a, b): frozenset(x for x in g.g if all(comm[x, y] in a for y in b))
        for a in normal
        for b in normal
        if a <= b
    }
    for a, b in product(normal, repeat=2):
        assert centralizer[a & b, b] == centralizer[a, join(a, b)]
    comparisons = 0
    for upper in normal:
        if any(comm[a, b] != g.one for a, b in product(upper, repeat=2)):
            continue
        coatoms = [
            v for v in normal if v < upper and not any(v < w < upper for w in normal)
        ]
        for k in range(2, len(coatoms) + 1):
            for selected in combinations(coatoms, k):
                labels = {centralizer[v, upper] for v in selected}
                for label in labels:
                    left = upper.intersection(
                        *(v for v in selected if centralizer[v, upper] == label)
                    )
                    right = upper.intersection(
                        *(v for v in selected if centralizer[v, upper] != label)
                    )
                    assert join(left, right) == upper
                    comparisons += 1
    return comparisons


def sign_action_group(shared):
    elements = list(product(range(3), range(3), range(2), range(2)))

    def mul(g, h):
        x, y, b, c = g
        u, v, d, e = h
        return (
            (x + (-1) ** b * u) % 3,
            (y + (-1) ** (b if shared else c) * v) % 3,
            b ^ d,
            c ^ e,
        )

    return Group(elements, mul, (0, 0, 0, 0))


def coupled_module(p, dimension, signs, action, name):
    vectors = list(product(range(p), repeat=dimension))

    def add(x, y):
        return tuple((a + b) % p for a, b in zip(x, y))

    def rotate(x, n):
        for _ in range(n % signs):
            x = action(x)
        return x

    def mul(g, h):
        x, b = g
        y, c = h
        return add(x, rotate(y, b)), (b + c) % signs

    elements = list(product(vectors, range(signs)))
    normal = {(x, 0) for x in vectors}
    centralizer = {g for g in elements if all(mul(g, n) == mul(n, g) for n in normal)}
    assert centralizer == normal
    # Three independent actions on data, plus a central coordinate. The
    # third sign is the sum of the first two signs; the top is not a box.
    fibres = {}
    for b, c in product(range(signs), repeat=2):
        q = (b, b, b, c, (b + c) % signs, 0)
        rows = [
            (u, v, rotate(add(u, v), b), w, t, z)
            for u, v, w, t, z in product(vectors, repeat=5)
        ]
        fibres[q] = rows
    # Data chart at position 2 is deliberately rotated as a function of the
    # common quotient label. Undoing the chart gives the homogeneous group
    # constraint data_2 = data_0 + data_1 with all signs equal.
    positions = range(6)
    parents = list(fibres)
    equivalence = {
        (i, j): all(
            (a[i] == b[i]) == (a[j] == b[j]) for a, b in product(parents, repeat=2)
        )
        for i, j in product(positions, repeat=2)
    }
    classes = {tuple(j for j in positions if equivalence[i, j]) for i in positions}
    assert classes == {(0, 1, 2), (3,), (4,), (5,)}

    local_orders = {}
    for group in classes:
        for label in {q[group[0]] for q in parents}:
            restricted_spaces = []
            for q, rows in fibres.items():
                if q[group[0]] != label:
                    continue
                # Origin zero is available for the enumeration in each chart.
                restricted_spaces.append(
                    {sum((row[i] for i in group), ()) for row in rows}
                )
            assert all(v == restricted_spaces[0] for v in restricted_spaces)
            rank = field_rank(restricted_spaces[0], p)
            assert p**rank == len(restricted_spaces[0])
            local_orders[group, label] = p**rank
    for q, rows in fibres.items():
        assert len(rows) == prod(local_orders[group, q[group[0]]] for group in classes)
        assert all(row[2] == rotate(add(row[0], row[1]), q[0]) for row in rows)
    mixed = {row[0] + row[1] + row[2] for rows in fibres.values() for row in rows}
    assert field_rank(mixed, p) > 2 * dimension
    return sum(map(len, fibres.values()))


def simplex():
    # Three binary samples cannot simultaneously realize both labels in
    # every nonzero linear functional on F2^3. Four affine-basis samples can.
    from itertools import combinations

    words = [tuple(bin(a & x).count("1") % 2 for a in range(1, 8)) for x in range(8)]
    covers = lambda choices: all(len({v[i] for v in choices}) == 2 for i in range(7))
    assert not any(covers(c) for c in combinations(words, 3))
    assert covers([words[i] for i in (0, 1, 2, 4)])
    # A forgotten coordinate determined by an unchanged coordinate has zero
    # parallel displacement even when its own unary projection is full.
    diagonal = [(x, x) for x in range(4)]
    assert {t[0] ^ s[0] for t, s in product(diagonal, repeat=2) if t[1] == s[1]} == {0}


def loop_product(x, y):
    # Bits 0,1 give the quotient and bit 2 gives the central kernel.
    return x ^ y ^ (4 if x & 3 == 3 and y & 1 else 0)


def nilpotent_loop():
    elements = range(8)
    right_div = {(loop_product(x, y), y): x for x, y in product(elements, repeat=2)}
    assert len(right_div) == 64
    assert all(len({loop_product(x, y) for y in elements}) == 8 for x in elements)

    def m(x, y, z):
        return loop_product(right_div[x, y], z)

    assert any(
        loop_product(loop_product(x, y), z) != loop_product(x, loop_product(y, z))
        for x, y, z in product(elements, repeat=3)
    )
    for x, y, z in product(elements, repeat=3):
        assert m(x, y, y) == m(y, y, x) == x
        for a, b, c in product((0, 4), repeat=3):
            assert m(x ^ a, y ^ b, z ^ c) == m(x, y, z) ^ a ^ b ^ c

    twist = lambda x: x ^ (4 if x & 1 else 0)
    assert all(
        twist(loop_product(x, y)) == loop_product(twist(x), twist(y))
        for x, y in product(elements, repeat=2)
    )
    # Two atoms y=x, y=twist(x) exclude half the locally possible quotient values.
    solutions = {
        (x, x, z)
        for x, z in product(elements, repeat=2)
        if x == twist(x) and z & 3 == x & 3
    }
    project = lambda s: tuple(v & 3 for v in s)
    quotient = {project(s) for s in solutions}
    assert len(quotient) == 2 and len({x & 3 for x in elements}) == 4
    directions = []
    for q in quotient:
        lifts = [s for s in solutions if project(s) == q]
        directions.append(
            {
                tuple((a ^ b) >> 2 for a, b in zip(s, t))
                for s, t in product(lifts, repeat=2)
            }
        )
    assert directions[0] == directions[1]
    d0 = field_rank(
        [tuple((v >> i) & 1 for v in q for i in range(2)) for q in quotient], 2
    )
    d1 = field_rank(directions[0], 2)
    assert (d0, d1) == (1, 2) and 2 ** (d0 + d1) == len(solutions)
    return {"layer_dimensions": [d0, d1], "solutions": len(solutions)}


def collapsing_reference():
    # Four-point affine template: parity on the top bits, plus same-top
    # even-data quadruples. Both relations are affine in the original chart.
    def m(x, y, z):
        a, b, c = x >> 1, y >> 1, z >> 1
        if a == b == c:
            bit = (x ^ y ^ z) & 1
        elif a == b:
            bit = z & 1
        elif b == c:
            bit = x & 1
        else:
            bit = y & 1
        return 2 * (a ^ b ^ c) + bit

    elements = range(4)
    low = [
        v
        for v in product(elements, repeat=4)
        if len({x >> 1 for x in v}) == 1 and sum(x & 1 for x in v) % 2 == 0
    ]
    assert all(m(x, y, y) == m(y, y, x) == x for x, y in product(elements, repeat=2))
    assert all(
        m(x, y, z) >> 1 == (x ^ y ^ z) >> 1 for x, y, z in product(elements, repeat=3)
    )
    low_set = set(low)
    assert all(
        tuple(m(a, b, c) for a, b, c in zip(x, y, z)) in low_set
        for x, y, z in product(low, repeat=3)
    )
    assert {m(0, y, 2) for y in (0, 1)} == {2}
    trans = lambda x: m(x, 0, 2)
    image = {trans(trans(x)) for x in elements}
    assert len(image) == 2 and {trans(trans(x)) for x in image} == image
    assert all(trans(trans(x)) == x for x in image)


def sign_changes():
    # (a,b)(c,d) = (a+(-1)^b c, b+d), with p=3.
    mul = lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % 3, x[1] ^ y[1])
    inv = lambda x: ((-((-1) ** x[1]) * x[0]) % 3, x[1])
    delta = lambda x, y: mul(inv(x), y)
    m = lambda x, y, z: mul(mul(x, inv(y)), z)
    e, n, t = (0, 0), (1, 0), (0, 1)
    assert delta(m(e, e, t), m(n, e, t)) == inv(n) != n
    # On the diagonal relation, use opposite orientations on the second odd coset.
    directions = [{(i, (-1) ** b * i % 3) for i in range(3)} for b in range(2)]
    assert [field_rank(s, 3) for s in directions] == [1, 1]
    assert field_rank(set.union(*directions), 3) == 2


def simultaneous_block_translations():
    # The diagonal in two copies of a 4-element domain. Both top patterns
    # 00, 11 lift. Enumerate the whole group of blockwise translations.
    relation = {(x, x) for x in range(4)}
    group = []
    for vector in product(range(2), repeat=4):

        def shift(i, x):
            return x ^ vector[2 * i + (x >> 1)]

        if all((shift(0, x), shift(1, y)) in relation for x, y in relation):
            group.append(vector)
    assert field_rank(group, 2) == 2
    ranks = {}
    for a, b in product(range(2), repeat=2):
        ranks[a, b] = field_rank([(v[a], v[2 + b]) for v in group], 2)
        fibre = [(x, y) for x, y in relation if (x >> 1, y >> 1) == (a, b)]
        if fibre:
            assert 2 ** ranks[a, b] == len(fibre)
    assert ranks == {(0, 0): 1, (0, 1): 2, (1, 0): 2, (1, 1): 1}


def quasigroups():
    # Noncommuting automorphisms of F2^2 produce an affine Latin square.
    swap = lambda x: (x >> 1) | ((x & 1) << 1)
    shear = lambda x: x ^ ((x & 1) << 1)
    op = lambda x, y: swap(x) ^ shear(y) ^ 1
    assert swap(shear(1)) != shear(swap(1))
    values = range(4)
    e = op(0, 0)
    r = {op(x, 0): x for x in values}
    l = {op(0, y): y for y in values}
    plus = lambda x, y: op(r[x], l[y])
    assert all(plus(x, y) == x ^ y ^ e for x, y in product(values, repeat=2))
    assert all(
        op(a ^ b ^ c, x ^ y ^ z) == op(a, x) ^ op(b, y) ^ op(c, z)
        for a, b, c, x, y, z in product(values, repeat=6)
    )
    # An order-eight nonabelian 2-group, and the graph of S3 multiplication.
    dihedral = [(a, b) for a in range(4) for b in range(2)]
    dm = lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % 4, x[1] ^ y[1])
    center = [x for x in dihedral if all(dm(x, y) == dm(y, x) for y in dihedral)]
    assert set(center) == {(0, 0), (2, 0)}
    g = perm_group(3, False)
    assert any(g.mul(x, y) != g.mul(y, x) for x, y in product(g.g, repeat=2))
    for modulus in (2, 3, 5):
        # A homogeneous row has a constant-zero endomorphism; extra pinned
        # rows distinguish a feasible right side from an inconsistent one.
        rows = [(x, y, (x + y) % modulus) for x, y in product(range(modulus), repeat=2)]
        assert len(rows) == modulus**2 and (0, 0, 0) in rows and (0, 0, 1) not in rows


STAR = 2
DOMAINS = [range(3)] * 6 + [range(2)] * 2
SCOPES = [(0, 1, 2), (0, 3), (4, 5), (6, 7)]


def active(i, value):
    return i >= 6 or value != STAR


def legal(row, offset, opposite):
    a, b, c, d, u, v, h, k = row
    return (
        (a == STAR) == (b == STAR) == (c == STAR)
        and (a == STAR or a ^ b ^ c == offset)
        and (a == STAR) != (d == STAR)
        and ((u == STAR) != (v == STAR)) == opposite
        and (opposite or u == STAR or u == v)
        and h ^ k == offset
    )


def operation(x, y, z):
    if STAR not in (x, y, z):
        return x ^ y ^ z
    return z if (x == STAR) == (y == STAR) else x


def reconstruct(unary, pairs, atoms):
    positions = tuple(range(len(unary)))
    gated = [i for i in positions if len({active(i, v) for v in unary[i]}) == 2]

    def same_event(i, j):
        return i == j or all(active(i, a) == active(j, b) for a, b in pairs[i, j])

    def linked(i, j):
        if i == j:
            return True
        return len({(active(i, a), active(j, b)) for a, b in pairs[i, j]}) == 2

    events = {tuple(j for j in positions if same_event(i, j)) for i in positions}
    components = {tuple(j for j in gated if linked(i, j)) for i in gated}
    exponents = {}
    for event in events:
        equations = []
        for scope, table in atoms.items():
            local = [i for i in event if i in scope]
            if not local:
                continue
            # Fixed ordering of atom argument places supplies this local choice.
            patterns = {tuple(active(i, a) for i, a in zip(scope, r)) for r in table}
            pattern = min(t for t in patterns if t[scope.index(local[0])])
            projected = {
                tuple(r[scope.index(i)] for i in local)
                for r in table
                if tuple(active(i, a) for i, a in zip(scope, r)) == pattern
            }
            origin = min(projected)
            direction = {tuple(a ^ b for a, b in zip(t, origin)) for t in projected}
            # The projected direction has a bounded truth table. Enumerate its dual.
            for test in product(range(2), repeat=len(local)):
                if all(sum(a * b for a, b in zip(test, v)) % 2 == 0 for v in direction):
                    equations.append(
                        [test[local.index(i)] if i in local else 0 for i in event]
                    )
        exponents[event] = len(event) - field_rank(equations, 2)

    always = tuple(i for i in positions if i not in gated)
    count = 2 ** exponents.get(always, 0)
    for component in components:
        anchor = component[0]  # All anchors must give the same local sum.
        for i in component:
            on = tuple(j for j in component if same_event(i, j))
            off = tuple(j for j in component if j not in on)
            subtotal = 2 ** exponents.get(on, 0) + 2 ** exponents.get(off, 0)
            if i == anchor:
                component_total = subtotal
            assert subtotal == component_total
        count *= component_total
    return count


def gated_systems():
    totals = []
    for offset, opposite in product(range(2), (False, True)):
        solutions = [r for r in product(*DOMAINS) if legal(r, offset, opposite)]
        unary = [{r[i] for r in solutions} for i in range(8)]
        pairs = {
            (i, j): {(r[i], r[j]) for r in solutions}
            for i, j in product(range(8), repeat=2)
            if i != j
        }
        atoms = {a: {tuple(r[i] for i in a) for r in solutions} for a in SCOPES}
        for scope, table in atoms.items():
            for x, y, z in product(table, repeat=3):
                assert tuple(operation(a, b, c) for a, b, c in zip(x, y, z)) in table
        assert reconstruct(unary, pairs, atoms) == len(solutions)
        # Formula (5), computed independently by counting pairs with the
        # complement fixed, including the unchanging positions in each fibre.
        orders = {}
        groups = [(0, 1, 2, 3), (4, 5), (6, 7)]
        for group in groups:
            for value in {active(group[0], r[group[0]]) for r in solutions}:
                chosen = [
                    r for r in solutions if active(group[0], r[group[0]]) == value
                ]
                buckets = Counter(
                    (
                        tuple(active(i, a) for i, a in enumerate(r)),
                        tuple(a for i, a in enumerate(r) if i not in group),
                    )
                    for r in chosen
                )
                pairs_count = sum(n * n for n in buckets.values())
                assert pairs_count % len(chosen) == 0
                orders[group, value] = pairs_count // len(chosen)
        parent_counts = Counter(
            tuple(active(i, a) for i, a in enumerate(r)) for r in solutions
        )
        assert all(
            n == prod(orders[group, q[group[0]]] for group in groups)
            for q, n in parent_counts.items()
        )
        totals.append(len(solutions))

    # A surviving nonabelian (1,2) block: two duplicate coordinates must
    # contribute only once. Two copies of the same kernel with opposite top
    # labels under an independent second coordinate are also allowed.
    saturated = [
        (a, a, b) for a, b in product(range(3), repeat=2) if (a == STAR) != (b == STAR)
    ]
    assert len(saturated) == 1 * 2 + 2 * 1
    assert len({a for a, _, _ in saturated}) == 3
    assert prod((3, 3)) != len(saturated)
    return totals


def opposition_fibres():
    # Two paths on 3 and 2 vertices. Adjacent decoded blocks must differ.
    # Unary alphabet 0 is in the singleton block, 1,2 in the double block.
    fibres = {}
    for q in product(range(2), repeat=5):
        if sum(q) % 2:
            continue
        rows = set()
        for raw in product(range(3), repeat=5):
            if all((raw[i] == 0) != (raw[j] == 0) for i, j in [(0, 1), (1, 2), (3, 4)]):
                rows.add(tuple(3 * b + (2 - a if b else a) for b, a in zip(q, raw)))
        fibres[q] = rows
    return fibres


def hidden_count(fibres):
    n = len(next(iter(fibres)))

    # Brute force implements just the bounded parallel decision queries.
    # Internally pinning a real value selects a possibly smaller set of parents.
    def support_size(scope, pin=None):
        values = []
        for rows in fibres.values():
            visible = [r for r in rows if pin is None or r[pin[0]] == pin[1]]
            if visible:
                values.append(len({tuple(r[i] for i in scope) for r in visible}))
        assert values and len(set(values)) == 1
        return max(values)

    unary = [support_size((i,)) for i in range(n)]
    related = {(i, i) for i in range(n)}
    for i, j in combinations(range(n), 2):
        if support_size((i, j)) < unary[i] * unary[j]:
            related.update(((i, j), (j, i)))
    components = {tuple(j for j in range(n) if (i, j) in related) for i in range(n)}
    factors = []
    for component in sorted(components):
        possible_weights = set()
        for x in component:
            supports = [{row[x] for row in rows} for rows in fibres.values()]
            for anchor in set.union(*supports):
                # Two replicas sharing the same parent have values anchor,a at x.
                choices = set.union(*(s for s in supports if anchor in s))
                assert all(s == choices for s in supports if anchor in s)
                possible_weights.add(
                    sum(
                        prod(support_size((y,), (x, a)) for y in component if y != x)
                        for a in choices
                    )
                )
        assert len(possible_weights) == 1
        factors.append(possible_weights.pop())
    return factors


def successive_quotients(fibres):
    # On the same six-value instance first forget the affine bit, then
    # the private decorations, and finally sum the two Boolean readings.
    def decode(q, row):
        return tuple(2 - (a % 3) if b else a % 3 for a, b in zip(row, q))

    fine = {decode(q, r) for q, rows in fibres.items() for r in rows}
    assert {
        len({q for q, rows in fibres.items() if any(decode(q, r) == s for r in rows)})
        for s in fine
    } == {16}
    labels = {tuple(v != 0 for v in s) for s in fine}
    assert len(labels) == 4
    for t in labels:
        weight = prod(2 if value else 1 for value in t)
        assert sum(tuple(v != 0 for v in s) == t for s in fine) == weight
    final = 1
    for component in ((0, 1, 2), (3, 4)):
        readings = {tuple(t[i] for i in component) for t in labels}
        final *= sum(prod(2 if active else 1 for active in r) for r in readings)
    assert 16 * final == sum(map(len, fibres.values()))


def mass(w, a, free):
    return sum(
        value
        for b, value in w.items()
        if all(x == y for i, (x, y) in enumerate(zip(a, b)) if i not in free)
    )


def split(w, a, atoms):
    value = Fraction(1)
    for n in range(1, len(atoms) + 1):
        for subset in combinations(atoms, n):
            factor = mass(w, a, set.union(*subset))
            value *= Fraction(factor) ** (1 if n % 2 else -1)
    return value


def cube_weights():
    points = list(product(range(2), repeat=3))
    balanced = 0
    for entries in product((1, 2), repeat=8):
        w = dict(zip(points, entries))
        if all(
            mass(w, a, {i}) * mass(w, a, {j}) == w[a] * mass(w, a, {i, j})
            for a in points
            for i, j in combinations(range(3), 2)
        ):
            balanced += 1
            assert all(split(w, a, [{0}, {1}, {2}]) == w[a] for a in points)
    assert balanced == 8
    # Three atom quotients with a shared coarser label. Already rational
    # weights can occur after an earlier join-class denominator.
    rational = {
        (a, b, c, h): Fraction((2 + a + h) * (3 + b + 2 * h) * (5 + c + h), 7 + 2 * h)
        for a, b, c, h in product(range(2), repeat=4)
    }
    assert all(split(rational, a, [{0}, {1}, {2}]) == w for a, w in rational.items())

    # Numerical cross-check of geometric averaging when the total fibre
    # is constant. The two nonconstant unary weights would not themselves
    # be admissible on a full affine sort with its addition graph.
    q = [(a, 1 - a, b) for a, b in product(range(2), repeat=2)]
    weights = [(2, 5), (2, 5), (3, 3)]
    lifts = [prod(w[v] for w, v in zip(weights, row)) for row in q]
    power = prod(prod(w) for w in weights)
    assert len(set(lifts)) == 1 and power == lifts[0] ** 2
    assert len(q) * lifts[0] == sum(lifts) == 120
    for p in (2, 3):
        for w in product((1, 2, 3), repeat=p):
            rank_one = all(
                w[(a + b) % p] * w[0] == w[a] * w[b]
                for a, b in product(range(p), repeat=2)
            )
            assert rank_one == (len(set(w)) == 1)
    # Without equal completed fibre sizes the geometric reconstruction fails.
    assert (1 + 2) ** 2 != 2**2 * (1 * 2)
    return balanced


def groups():
    def cyclic_action(p, powers, order):
        def multiply(g, h):
            u, a = g
            v, b = h
            return (
                tuple((x + pow(s, a, p) * y) % p for x, y, s in zip(u, v, powers)),
                (a + b) % order,
            )

        return Group(
            product(product(range(p), repeat=len(powers)), range(order)),
            multiply,
            ((0,) * len(powers), 0),
        )

    s3 = perm_group(3, False)

    def swap_product(g, h):
        x, y, b = g
        u, v, c = h
        if b:
            u, v = v, u
        return s3.mul(x, u), s3.mul(y, v), b ^ c

    sl = sl2(3)
    yield "D8", cyclic_action(4, (3,), 2)
    yield (
        "Q8",
        Group(
            product(range(4), range(2)),
            lambda g, h: (
                (g[0] + (-1) ** g[1] * h[0] + 2 * g[1] * h[1]) % 4,
                g[1] ^ h[1],
            ),
            (0, 0),
        ),
    )
    yield "A4", perm_group(4, True)
    yield "C3^2:C2", cyclic_action(3, (2, 2), 2)
    yield "C5:C4", cyclic_action(5, (2,), 4)
    yield "SL2(3)", sl
    yield (
        "S3 x S3",
        Group(
            product(s3.g, repeat=2),
            lambda g, h: (s3.mul(g[0], h[0]), s3.mul(g[1], h[1])),
            (s3.one, s3.one),
        ),
    )
    yield (
        "GL2(3)",
        Group(
            (x for x in product(range(3), repeat=4) if (x[0] * x[3] - x[1] * x[2]) % 3),
            sl.mul,
            sl.one,
        ),
    )
    yield "C3^3:C2", cyclic_action(3, (2, 2, 1), 2)
    yield (
        "S3 wr C2",
        Group(product(s3.g, s3.g, range(2)), swap_product, (s3.one, s3.one, 0)),
    )


def check_group(name, group):
    values = sorted(group.g)
    index = {v: i for i, v in enumerate(values)}
    one = index[group.one]
    ids = range(len(values))
    mul = [[index[group.mul(x, y)] for y in values] for x in values]
    inv = [index[group.inv[x]] for x in values]
    conj = [[mul[mul[x][y]][inv[x]] for y in ids] for x in ids]
    comm = [[mul[conj[x][y]][inv[y]] for y in ids] for x in ids]
    classes = {frozenset(col) for col in zip(*conj)}
    start = frozenset((one,))
    normals, pending = {start}, [start]
    while pending:
        base = pending.pop()
        for orbit in classes:
            if orbit <= base:
                continue
            # base is normal. Its right products by the orbit generate the join.
            seen, queue = set(base), list(base)
            while queue:
                x = queue.pop()
                for y in orbit:
                    z = mul[x][y]
                    if z not in seen:
                        seen.add(z)
                        queue.append(z)
            nxt = frozenset(seen)
            if nxt not in normals:
                normals.add(nxt)
                pending.append(nxt)
    labels = {k: [min(mul[x][y] for y in k) for x in ids] for k in normals}
    factors = parents = mixed = 0
    for n in normals:
        by_centralizer = defaultdict(list)
        for k in normals:
            upper = frozenset(mul[x][y] for x in n for y in k)
            if upper == k or any(k < middle < upper for middle in normals):
                continue
            if any(comm[x][y] not in k for x in n for y in n):
                continue
            # Actual quotient group G/K. The visible atom is NK/K.
            central = frozenset(x for x in ids if all(comm[x][y] in k for y in n))
            assert central in normals
            by_centralizer[central].append(k)
            factors += 1
        if not by_centralizer:
            continue
        # T is the simultaneous image of G in these G/K, with G/N also retained.
        # Comparing two quotient labels via their true binary projection recovers
        # equality of the pulled-back equivalences without comparing group names.
        for c, d in combinations(by_centralizer, 2):
            pairs = set(zip(labels[c], labels[d]))
            assert len(pairs) > min(len(set(labels[c])), len(set(labels[d])))
        observations = [k for block in by_centralizer.values() for k in block]
        fibre_groups = defaultdict(list)
        for x in ids:
            fibre_groups[labels[n][x]].append(x)
        local_sizes = {}
        for fibre in fibre_groups.values():
            rows = {tuple(labels[k][x] for k in observations) for x in fibre}
            sizes = []
            for central, block in by_centralizer.items():
                visible = {tuple(labels[k][x] for k in block) for x in fibre}
                sizes.append(len(visible))
                key = central, labels[central][fibre[0]]
                assert local_sizes.setdefault(key, len(visible)) == len(visible)
            assert len(rows) == prod(sizes), (name, n, fibre)
            parents += 1
            mixed += len(sizes) > 1
    return factors, parents, mixed


def subspaces(p, width):
    """Each scalar subspace once, by the reduced row echelon form of a basis."""
    for dimension in range(width + 1):
        for pivots in combinations(range(width), dimension):
            entries = [
                (i, j)
                for i, k in enumerate(pivots)
                for j in range(k + 1, width)
                if j not in pivots
            ]
            for free in product(range(p), repeat=len(entries)):
                basis = [[int(j == k) for j in range(width)] for k in pivots]
                for (i, j), coefficient in zip(entries, free):
                    basis[i][j] = coefficient
                space = {(0,) * width}
                for row in basis:
                    space = {
                        tuple((x + a * y) % p for x, y in zip(v, row))
                        for v in space
                        for a in range(p)
                    }
                yield basis, space


def modules(name, p, degree, order, characters):
    # Three sites, each simple as a module for the indicated top group.
    # In degree two use the order-three action of F4* on its additive group.
    tops = list(product(range(order), repeat=len(characters[0])))

    def exponent(i, t):
        return sum(a * b for a, b in zip(characters[i], t)) % order

    def act(i, v, t):
        e = exponent(i, t)
        if degree == 1:
            scalar = p - 1 if order == 2 else 2
            return (v[0] * pow(scalar, e, p) % p,)
        u, w = v
        for _ in range(e):
            u, w = w, u ^ w
        return u, w

    def at(v, i):
        return v[degree * i : degree * (i + 1)]

    kernels = [frozenset(t for t in tops if exponent(i, t) == 0) for i in range(3)]
    blocks = [tuple(i for i in range(3) if kernels[i] == k) for k in set(kernels)]
    generators = [t for t in tops if sum(t) == 1]
    total = subdirect = hidden = 0
    for basis, w in subspaces(p, 3 * degree):
        total += 1
        if any(
            tuple(a for i in range(3) for a in act(i, at(v, i), t)) not in w
            for t in generators
            for v in basis
        ):
            continue
        if any(len({at(v, i) for v in w}) != p**degree for i in range(3)):
            continue
        subdirect += 1
        assert len(w) == prod(
            len({tuple(at(v, i) for i in j) for v in w}) for j in blocks
        )
        hidden += len(w) < p ** (3 * degree) and all(
            len({(at(v, i), at(v, j)) for v in w}) == p ** (2 * degree)
            for i, j in combinations(range(3), 2)
        )
    return hidden


def chart_control():
    # C3:C4 with inversion. A centralizer class has TWO different atom blocks.
    values = list(product(range(3), range(4)))

    def heap(x, y, z):
        return (
            (x[0] + (-1) ** ((x[1] - y[1]) % 2) * (z[0] - y[0])) % 3,
            (x[1] - y[1] + z[1]) % 4,
        )

    def diff(pair):
        x, y = pair
        return (y[0] - x[0]) % 3

    def wrong(pair):
        return (-1) ** (pair[0][1] // 2) * diff(pair) % 3

    failures = 0
    for sign in range(2):
        pairs = [
            (x, y)
            for x, y in product(values, repeat=2)
            if x[1] == y[1] and x[1] % 2 == sign
        ]
        for a, b, c in product(pairs, repeat=3):
            out = tuple(heap(*coords) for coords in zip(a, b, c))
            assert diff(out) == (diff(a) - diff(b) + diff(c)) % 3
            failures += wrong(out) != (wrong(a) - wrong(b) + wrong(c)) % 3
    assert failures
    return failures


def unequal_blocks():
    # A=(*,0,1), with label comparison, opposition and a gated affine parity.
    # Every connected label component has two readings and affine constraints
    # in a fixed reading. A label component has at most two readings.
    star = 2
    rows = []
    for row in product(range(3), repeat=6):
        labels = tuple(int(a != star) for a in row)
        if not (
            labels[0] == labels[1] == labels[2] != labels[3] and labels[4] == labels[5]
        ):
            continue
        if labels[0] and sum(row[:3]) % 2:
            continue
        rows.append((row, labels))

    def m(x, y, z):
        if star not in (x, y, z):
            return x ^ y ^ z
        return z if (x == star) == (y == star) else x

    assert all(m(x, y, y) == m(y, y, x) == x for x, y in product(range(3), repeat=2))
    support = {r for r, _ in rows}
    assert all(
        tuple(m(*column) for column in zip(x, y, z)) in support
        for x, y, z in product(support, repeat=3)
    )
    j1, j2 = (0, 1, 2, 3), (4, 5)
    for x, y in combinations(range(6), 2):
        binary = {(t[x], t[y]) for _, t in rows}
        assert (len(binary) == 2) == ((x in j1) == (y in j1))
    local = {}
    for group in (j1, j2):
        for x in group:
            for label in range(2):
                sliced = [(r, t) for r, t in rows if t[x] == label]
                buckets = Counter(
                    (t, tuple(a for i, a in enumerate(r) if i not in group))
                    for r, t in sliced
                )
                ratio = Fraction(sum(n * n for n in buckets.values()), len(sliced))
                directions = {
                    tuple((a[i] ^ b[i]) for i in group)
                    for a, t in sliced
                    for b, u in sliced
                    if t == u
                }
                assert ratio == len(directions)
                canonical = sliced[0][1][group[0]]
                assert local.setdefault((group, canonical), ratio) == ratio
    for t, count in Counter(t for _, t in rows).items():
        assert count == local[j1, t[0]] * local[j2, t[4]]
    assert len(rows) == 30
    a = [local[j1, i] for i in range(2)]
    b = [local[j2, i] for i in range(2)]
    assert (a, b) == ([2, 4], [1, 4])
    assert sum(a[i] * b[1 - i] for i in range(2)) == 12
    return a, b


def weights(a, b):
    points = list(product(range(2), repeat=3))
    # Products of actual (5) weights with a reciprocal fibre size from the
    # two-block equivalence. Freeing i,j retains a nontrivial common label h.
    table = {(h, i, j): a[i] * b[j] / (1 + h) ** 2 for h, i, j in points}
    assert any(w.denominator > 1 for w in table.values())

    def mass(v, axes):
        return sum(
            w
            for z, w in table.items()
            if all(z[i] == v[i] or i in axes for i in range(3))
        )

    for v, w in table.items():
        assert mass(v, (1,)) * mass(v, (2,)) / mass(v, (1, 2)) == w
        split = prod(
            mass(v, axes) ** ((-1) ** (k + 1))
            for k in (1, 2, 3)
            for axes in combinations(range(3), k)
        )
        assert split == w
    good = 0
    for u, v, w, z in product(range(1, 4), repeat=4):
        total = u + v + w + z
        reconstruct = Fraction((u + v) * (u + w), total)
        assert (reconstruct == u) == (u * z == v * w)
        good += reconstruct == u
    # Rows (h,i), columns (h,j) form a proper subdirect product on eight cells.
    # Introduce a single bad cell in one join class and observe the erroneous lift.
    table = {(h, i, j): Fraction(1 + int((h, i, j) == (0, 1, 1))) for h, i, j in points}
    v = (0, 0, 0)
    assert mass(v, (1,)) * mass(v, (2,)) / mass(v, (1, 2)) == Fraction(4, 5) != table[v]
    return str(mass(v, (1,)) * mass(v, (2,)) / mass(v, (1, 2)))


def forks_and_projections():
    cube = list(product(range(2), repeat=3))

    def triple(x, y, z):
        return tuple(c if a == b else a for a, b, c in zip(x, y, z))

    tested = 0
    for mask in range(1, 1 << len(cube)):
        rows = {r for i, r in enumerate(cube) if mask & (1 << i)}
        if any(len({r[i] for r in rows}) < 2 for i in range(3)):
            continue
        if any(triple(x, y, z) not in rows for x, y, z in product(rows, repeat=3)):
            continue
        representatives = []
        for i in range(3):
            if all(len({(r[i], r[j]) for r in rows}) != 2 for j in representatives):
                representatives.append(i)
        assert {tuple(r[i] for i in representatives) for r in rows} == set(
            product(range(2), repeat=len(representatives))
        )
        tested += 1
    parity = {r for r in cube if sum(r) % 2 == 0}
    for i, j in combinations(range(3), 2):
        assert {(r[i], r[j]) for r in parity} == set(product(range(2), repeat=2))
    active = lambda rows: any(
        x[0] != y[0] and x[1:] == y[1:] for x, y in product(rows, repeat=2)
    )
    assert active(cube) and not active(parity)
    # Forget internal partial sums in a chain of ternary parity atoms.
    even6 = {r for r in product(range(2), repeat=6) if sum(r) % 2 == 0}
    assert all(len({r[:i] + r[i + 1 :] for r in even6}) == 32 for i in range(6))
    assert all((12**n) % (2 ** (n + 1)) == 0 for n in range(1, 9))
    mixed = {r + (c,) for r in parity for c in range(3)}
    assert len(mixed) == 2**2 * 3 and all(
        (x, y, z, 0) in mixed and (0, 0, 0, c) in mixed for x, y, z, c in mixed
    )
    return tested


def loop_and_six_value_example():
    def mul(x, y):
        return x ^ y ^ (4 if x % 4 == 3 and y % 2 else 0)

    domain = range(8)
    div = {(mul(x, y), y): x for x, y in product(domain, repeat=2)}

    def m(x, y, z):
        return mul(div[x, y], z)

    assert any(
        mul(mul(x, y), z) != mul(x, mul(y, z)) for x, y, z in product(domain, repeat=3)
    )
    for x, y, z in product(domain, repeat=3):
        assert m(x, y, y) == m(y, y, x) == x
        for u, v, w in product((0, 4), repeat=3):
            assert m(x ^ u, y ^ v, z ^ w) == (m(x, y, z) ^ u ^ v ^ w)
    # Repeated top labels (u,u,v,v) cancel both twist terms in the bottom parity.
    directions = {b for b in product(range(2), repeat=4) if sum(b) % 2 == 0}
    fibres = defaultdict(set)
    for x, y, z, w in product(domain, repeat=4):
        bits = tuple(a // 4 for a in (x, y, z, w))
        if x % 4 == y % 4 and z % 4 == w % 4 and bits in directions:
            fibres[x % 4, z % 4].add(bits)
    assert len(fibres) == 16 and all(v == directions for v in fibres.values())
    counts = Counter()
    for row in product(range(6), repeat=5):
        top = tuple(x // 3 for x in row)
        decoded = tuple(2 - x % 3 if b else x % 3 for b, x in zip(top, row))
        if sum(top) % 2 == 0 and all(
            (decoded[i] == 0) != (decoded[j] == 0) for i, j in ((0, 1), (1, 2), (3, 4))
        ):
            counts[top] += 1
    assert len(counts) == 16 and set(counts.values()) == {24}
    # A solitary ordered parity fact is moved even though its target relation is symmetric.
    scope = (0, 1, 2, 3, 4)
    swap = lambda row: tuple({3: 4, 4: 3}.get(i, i) for i in row)
    assert scope != swap(scope) and {scope, swap(scope)} == {
        swap(scope),
        swap(swap(scope)),
    }
    return sum(counts.values())


def five_group_counts():
    records = []
    for degree in (3, 4, 5):
        group = perm_group(degree, degree != 3)
        unit = {group.one}
        if degree == 3:
            normal = perm_group(3, True).g
            records.append(
                group_layers("S3", group, [unit, normal, group.g], [3, 2], normal)
            )
        elif degree == 4:
            normal = {x for x in group.g if group.mul(x, x) == group.one}
            records.append(
                group_layers("A4", group, [unit, normal, group.g], [2, 3], normal)
            )
        else:
            records.append(group_layers("A5", group, [unit, group.g], [None], group.g))
    for p in (3, 5):
        group = sl2(p)
        center = {group.one, (p - 1, 0, 0, p - 1)}
        if p == 3:
            normal = {x for x in group.g if group.mul(x, x) in center}
            chain, primes = [{group.one}, center, normal, group.g], [2, 2, 3]
        else:
            normal = center
            chain, primes = [{group.one}, center, group.g], [2, None]
        records.append(group_layers("SL2(%s)" % p, group, chain, primes, normal))
    return records


def nand_polymorphisms():
    counts = []
    for arity in (1, 2, 3):
        words = range(2**arity)
        mask = len(words) - 1
        found = set()
        for table in product(range(2), repeat=len(words)):
            if all(
                table[mask ^ (x & y)] == 1 - (table[x] & table[y])
                for x, y in product(words, repeat=2)
            ):
                found.add(table)
        expected = {tuple((x >> j) & 1 for x in words) for j in range(arity)}
        assert found == expected
        counts.append(len(found))
    return counts


def base_column_test():
    matrix = [[1, 0, 0], [2, 0, 0], [1, 1, 0], [1, 0, 1]]
    gram = multiply(matrix, list(zip(*matrix)))
    square = multiply(gram, gram)
    c = multiply(square, square)
    assert c[1] == [2 * x for x in c[0]] and c[0][0] == 373
    assert 432**4 != 373**2 * 501 * 500

    def signature(rows):
        return tuple(prod(c[i][j] for i in rows) for j in range(4))

    face = (0, 1, 2)
    tested = 0
    for length in range(7):
        accepted = {signature(rows) for rows in product(face, repeat=length)}
        for rows in product(range(4), repeat=length):
            assert (signature(rows) in accepted) == all(i in face for i in rows)
            tested += 1
    graphs = 0
    for left, right in product(range(3), repeat=2):
        edge_set = list(product(range(left), range(right)))
        allowed = {signature(rows) for rows in product(face, repeat=left)}
        for mask in range(1 << len(edge_set)):
            edges = [edge for i, edge in enumerate(edge_set) if mask & (1 << i)]
            histogram = Counter()
            for assignment in product(range(4), repeat=left + right):
                rows, cols = assignment[:left], assignment[left:]
                u = prod(c[rows[x]][cols[y]] for x, y in edges)
                v = prod(c[rows[x]][3] for x, _ in edges)
                w = prod(c[0][cols[y]] for _, y in edges)
                histogram[signature(rows), u, v, w] += 1
            count = sum(
                n
                for (key, u, v, w), n in histogram.items()
                if key in allowed and u * c[0][3] ** len(edges) == v * w
            )
            independent = 0
            for bits in product(range(2), repeat=left + right):
                if all(not (bits[x] and bits[left + y]) for x, y in edges):
                    independent += 2 ** (left - sum(bits[:left])) * 3 ** sum(
                        bits[left:]
                    )
            assert count == independent
            graphs += 1
    return {"row_strings": tested, "bipartite_graphs": graphs}


def tiny_counts():
    """Test copy pinning against a separate count on the actual quotient graphs."""
    cases = 0
    for d, n in product(range(3), repeat=2):
        source_pairs = list(product(range(n), repeat=2))
        target_pairs = list(product(range(d), repeat=2))
        for tm in range(1 << len(target_pairs)):
            target = {e for i, e in enumerate(target_pairs) if tm >> i & 1}
            automorphisms = sum(
                all((p[x], p[y]) in target for x, y in target)
                for p in permutations(range(d))
            )
            for sm in range(1 << len(source_pairs)):
                source = [e for i, e in enumerate(source_pairs) if sm >> i & 1]
                assignments = [
                    t
                    for t in product(range(d), repeat=n)
                    if all((t[x], t[y]) in target for x, y in source)
                ]
                endomorphisms = [
                    p
                    for p in product(range(d), repeat=d)
                    if all((p[x], p[y]) in target for x, y in target)
                ]
                pin_lists = [
                    [(j, a) for j, a in enumerate(pattern) if a < d]
                    for pattern in product(range(d + 1), repeat=n)
                ]
                if n and d >= 2:
                    pin_lists.append([(0, 0), (0, 1)])
                for pins in pin_lists:
                    exact = sum(all(t[x] == a for x, a in pins) for t in assignments)
                    maps = [
                        p
                        for p in endomorphisms
                        for t in assignments
                        if all(t[x] == p[a] for x, a in pins)
                    ]
                    pairs = list(combinations(range(d), 2))
                    signed = sum(
                        (-1) ** k
                        * sum(all(p[x] == p[y] for x, y in collisions) for p in maps)
                        for k in range(len(pairs) + 1)
                        for collisions in combinations(pairs, k)
                    )
                    for source_fact, target_fact in product((False, True), repeat=2):
                        allowed = not source_fact or target_fact
                        assert int(allowed) * signed == automorphisms * (
                            exact if allowed else 0
                        )
                        cases += 1
    return cases


def parity_moments():
    """Use true triple and unary tables with free and with zero total mass."""
    cube = list(product(range(2), repeat=3))
    dimensions = []
    for parity in (0, 1):
        support = [row for row in cube if sum(row) % 2 == parity]
        for zero_mass in (True, False):
            # Unknowns are six unary entries, followed by joint entries.
            compat, observed = [], []
            for i, a in product(range(3), range(2)):
                compat.append(
                    [int((i, a) == divmod(j, 2)) for j in range(6)]
                    + ([0] if zero_mass else [])
                )
                observed.append([int(i == j and a == 1) for j in range(3)])
            for row in support:
                compat.append(
                    [int(row[j // 2] == j % 2) for j in range(6)]
                    + ([1] if zero_mass else [])
                )
                observed.append([0, 0, 0])
            stacked = [v + w for v, w in zip(compat, observed)]
            rank = field_rank(stacked, 2) - field_rank(compat, 2)
            exact = [
                tuple(a ^ b for a, b in zip(row, support[0])) if zero_mass else row
                for row in support
            ]
            assert rank == field_rank(exact, 2)
            dimensions.append(rank)
    assert dimensions == [2, 2, 2, 3]
    return dimensions


def threshold_search():
    tested = 0
    for length in range(1, 11):
        for count in range(1 << length):
            prefix, completed = 0, set()
            while len(completed) < length:
                index = max(set(range(length)) - completed)
                candidate = prefix | (1 << index)
                if candidate <= count:
                    prefix = candidate
                completed.add(index)
                assert prefix == (count >> index) << index
            assert prefix == count
            tested += 1
    return tested


def verify():
    records = {}
    records["prime_power_matrix_cases"] = prime_power_cases()
    records["parity_moment_dimensions"] = parity_moments()
    records["threshold_searches"] = threshold_search()
    records["group_coset_counts"] = five_group_counts()
    records["boolean_ternary_relations"] = boolean_ternaries()
    records["equivalence_graph_counts"] = sum(
        equivalence_graphs(b) for b in [(1, 2), (2, 3), (1, 1, 2)]
    )
    check_independent_encoding()
    common_refinement()
    extract_face()
    recover_grid()
    subdivision()
    boundary_cases()
    records["exposed_face"] = base_column_test()
    records["pinning_with_nullary_flags"] = tiny_counts()
    records["centralizer_tests"] = {}
    totals = [0, 0, 0]
    for name, group in groups():
        result = check_group(name, group)
        records["centralizer_tests"][name] = dict(
            zip(("atom_images", "fibres", "multigroup_fibres"), result)
        )
        totals = [x + y for x, y in zip(totals, result)]
    assert totals == [190, 301, 34]
    records["incoherent_chart_failures"] = chart_control()
    assert records["incoherent_chart_failures"] == 5832
    records["failed_cell_reconstruction"] = weights(*unequal_blocks())
    records["balanced_cube_tables"] = cube_weights()
    records["discriminator_subdirect_relations"] = forks_and_projections()
    records["gated_counts"] = gated_systems()
    records["loop"] = nilpotent_loop()
    records["opposition_count"] = loop_and_six_value_example()
    fibres = opposition_fibres()
    factors = hidden_count(fibres)
    assert (
        factors == [6, 4]
        and len(fibres) * prod(factors) == records["opposition_count"] == 384
    )
    successive_quotients(fibres)
    records["opposition_factors"] = factors
    collapsing_reference()
    simultaneous_block_translations()
    sign_changes()
    quasigroups()
    simplex()
    records["centralizer_transposition_splits"] = [
        check_transpositions("independent actions", sign_action_group(False)),
        check_transpositions("common action", sign_action_group(True)),
    ]
    records["coupled_module_lifts"] = [
        coupled_module(3, 1, 2, lambda v: ((-v[0]) % 3,), "S3"),
        coupled_module(2, 2, 3, lambda v: (v[1], v[0] ^ v[1]), "A4"),
    ]
    records["proper_modules_with_full_pairs"] = [
        modules("independent signs", 3, 1, 2, ((1, 0), (0, 1), (1, 1))),
        modules("nested kernels", 5, 1, 4, ((1,), (1,), (2,))),
        modules("equal kernels", 7, 1, 3, ((1,), (1,), (2,))),
        modules("equal characters", 7, 1, 3, ((1,), (1,), (1,))),
        modules("distinct kernels", 2, 2, 3, ((1, 0), (0, 1), (1, 1))),
        modules("Frobenius twist", 2, 2, 3, ((1,), (1,), (2,))),
    ]
    assert records["proper_modules_with_full_pairs"] == [0, 0, 0, 36, 0, 9]
    records["nand_polymorphism_counts"] = nand_polymorphisms()
    return {"status": "passed", "checks": records}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    report = verify()
    Path(__file__).with_name("verification.json").write_text(
        json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print("All finite checks passed. Results written to verification.json.")
