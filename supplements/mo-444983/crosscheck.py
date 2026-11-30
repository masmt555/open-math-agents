"""Independently calculate integer coefficient lists and compare each printed residue."""
import collections
import subprocess
import sys

POINT = 0xa0761d6478bd642f
MODULUS = 1 << 64


def extensions(shape):
    for i in range(len(shape) + 1):
        size = shape[i] if i < len(shape) else 0
        if i == 0 or shape[i - 1] > size:
            yield shape[:i] + (size + 1,) + shape[i + 1:]


def transpose(shape):
    return tuple(sum(width >= j for width in shape) for j in range(1, 1 + shape[0]))


def check(program, bound):
    table = {(): (1,)}
    process = subprocess.Popen([program, str(bound), "--profiles"], stdout=subprocess.PIPE, text=True)
    for n in range(1, bound + 1):
        following = collections.defaultdict(lambda: [1] + [0] * n)
        for shape, coeffs in table.items():
            for new in extensions(shape):
                for j, coefficient in enumerate(coeffs, 1):
                    following[new][j] += coefficient
        table = {k: tuple(v) for k, v in following.items()}
        residues = {}
        for shape in table:
            row = process.stdout.readline().strip().split()
            assert row[0] == "shape"
            key = tuple(map(int, row[1].split(",")))
            assert key not in residues and len(table[key]) == n + 1
            value = int(row[2])
            assert value == sum(c * POINT**j for j, c in enumerate(table[key])) % MODULUS
            assert table[key] == table[transpose(key)]
            residues[key] = value
        fixed = sum(k == transpose(k) for k in table)
        unique = len(set(residues.values()))
        assert unique == (len(table) + fixed) // 2
        assert list(map(int, process.stdout.readline().split())) == [n, len(table), fixed, unique, unique]
    assert not process.stdout.read() and process.wait() == 0
    print(f"Every diagram and residue agreed at every area through {bound}.")


if __name__ == "__main__":
    check(sys.argv[1], int(sys.argv[2]))
