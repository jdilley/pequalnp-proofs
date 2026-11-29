import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75937 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34645326370 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 24]⟩
    ]
    output := 25
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
