import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63886 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079394 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩
    ]
    output := 21
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
