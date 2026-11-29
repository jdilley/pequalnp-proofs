import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80340 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56486479623 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 26]⟩
    ]
    output := 27
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
