import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75166 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33080679 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 19]⟩
    ]
    output := 20
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
