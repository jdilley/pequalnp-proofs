import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64274 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160865 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 19]⟩
    ]
    output := 20
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
