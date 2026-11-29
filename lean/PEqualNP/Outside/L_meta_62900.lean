import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62900 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788068 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 19]⟩
    ]
    output := 20
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
