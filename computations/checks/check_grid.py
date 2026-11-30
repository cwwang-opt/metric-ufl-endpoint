"""Exact checks of LP trimming, ceiling and nearest-unit assignment on extreme rational data."""
from fractions import Fraction
from random import Random


def assign_unit(capacities, order):
    mass = Fraction(1)
    assignment = [Fraction(0)] * len(capacities)
    for i in order:
        assigned = min(capacities[i], mass)
        assignment[i] = assigned
        mass -= assigned
        if not mass:
            break
    assert mass == 0
    return assignment


def ceiling(x):
    return -(-x.numerator // x.denominator)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def run():
    rng = Random(20261128)
    clients = 0
    sites_removed = 0
    boundary_values = 0
    for k in range(600):
        m = rng.choice([2, 3, 4, 7, 12, 23])
        u = Fraction(1, 5000 * (m + 1))
        boundary = u / m
        small = Fraction(1, 2 ** rng.choice([32, 64, 128, 256, 521]))
        values = [0, small, boundary * (1 - small), boundary,
                  boundary * (1 + small), Fraction(1, m), Fraction(2, 3), 1 - small, 1]
        y = [Fraction(rng.choice(values)) for _ in range(m)]
        if sum(y) < 1:
            y[rng.randrange(m)] = Fraction(1)
        delta = 1 << (ceiling(m / u**2) - 1).bit_length()
        keep = [v >= boundary for v in y]
        sites_removed += keep.count(False)
        boundary_values += y.count(boundary)
        raised = [min(Fraction(1), v/(1-u)) if ok else Fraction(0)
                  for v, ok in zip(y, keep)]
        z = [Fraction(ceiling(v * delta), delta) for v in raised]
        assert all(0 <= v <= 1 for v in z) and sum(z) >= 1
        assert all(b <= (1 + u) * a / (1 - u) for a, b in zip(y, z))
        prices = [Fraction(rng.choice([0, 1, 3, 2**96, 2**250]), rng.choice([1, 11, 2**64]))
                  for _ in range(m)]
        assert dot(prices, z) <= (1 + u) / (1 - u) * dot(prices, y)
        positions = [Fraction(rng.randrange(m), rng.randrange(1, 6)) for _ in range(m)]
        for _ in range(5):
            location = rng.choice(positions + [Fraction(rng.randrange(m), 13)])
            distances = [abs(location - p) for p in positions]
            # Average two feasible assignments, in arbitrary orders, to test non-extreme inputs.
            orders = [rng.sample(range(m), k=m) for _ in range(2)]
            assignments = [assign_unit(y, order) for order in orders]
            x = [(a+b)/2 for a, b in zip(*assignments)]
            retained = sum(value for value, ok in zip(x, keep) if ok)
            assert retained >= 1 - u
            normalized = [v / retained if ok else Fraction(0) for v, ok in zip(x, keep)]
            assert all(v <= bound for v, bound in zip(normalized, raised))
            nearest = assign_unit(z, sorted(range(m), key=distances.__getitem__))
            assert dot(distances, nearest) <= dot(distances, normalized)
            assert dot(distances, normalized) <= dot(distances, x) / (1 - u)
            radius = max(d for d, v in zip(distances, nearest) if v)
            assert radius <= delta * dot(distances, nearest)
            clients += 1
    assert sites_removed and boundary_values
    print(f"600 instances, {clients} client assignments, {sites_removed} small sites removed, "
          f"{boundary_values} coordinates exactly at the retained threshold")


if __name__ == "__main__":
    run()
