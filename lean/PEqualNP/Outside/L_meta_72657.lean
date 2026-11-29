import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72657 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20530657 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩
    ]
    output := 23
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
