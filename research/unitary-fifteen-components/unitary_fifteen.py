"""Replay the fifteen-odd-prime cases. All bounds use integer arithmetic."""
import json
from unitary_components import search
from unitary_crosscheck import run


if __name__ == "__main__":
    limits = {
        2: 6400128, 3: 50000, 4: 100002, 5: 3200064, 6: 50000,
        7: 6400128, 8: 3200064, 9: 50000, 10: 50000,
        11: 1600032, 12: 12800256,
    }
    record = {}
    for exponent, limit in limits.items():
        primary = search(15, limit, fixed_three=exponent)
        assert not primary["frontier"] and not primary["candidates"], primary
        row = {"exponent": exponent, "primary": primary}
        if exponent in (3, 4, 6, 9, 10):
            secondary = run(15, fixed_three=exponent)
            assert not secondary["solutions"], secondary
            row["independent"] = secondary
        record[exponent] = row
    print(json.dumps(record, indent=2))
