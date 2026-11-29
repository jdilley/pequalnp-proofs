import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61259

def T_num : Nat := 24550465

def bitAt (n i j : Nat) : Bool := n.testBit (5 * i + j)

def pairsTF : List (Nat × Nat) :=
  ((List.range 5).flatMap fun i1 =>
    (List.range 5).flatMap fun j1 =>
      if bitAt T_num i1 j1 then
        ((List.range 5).filter (fun i2 => !bitAt T_num i2 j1)).map (fun i2 => (5 * i1 + j1, 5 * i2 + j1)) ++
        ((List.range 5).filter (fun j2 => !bitAt T_num i1 j2)).map (fun j2 => (5 * i1 + j1, 5 * i1 + j2))
      else []).take 48

theorem pairsTF_len : pairsTF.length = 48 := by decide

theorem pairsTF_sound :
    pairsTF.all (fun p => decide (p.1 < 25) && decide (p.2 < 25) &&
      T_num.testBit p.1 && !T_num.testBit p.2) = true := by decide

theorem allTrueCovered :
    (List.range 25).all (fun k =>
      !T_num.testBit k || pairsTF.any (fun p => p.1 == k)) = true := by decide

theorem allFalseCovered :
    (List.range 25).all (fun k =>
      T_num.testBit k || pairsTF.any (fun p => p.2 == k)) = true := by decide

abbrev W := BitVec 96
abbrev H := BitVec 48

def sep (x : W) : H := ((x >>> 48) &&& ~~~x).setWidth 48
def goal : W := (-1 : H) ++ (0 : H)
def ops (x y : W) : List W := [x &&& y, x ||| y]
abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def packList (ps : List (Nat × Nat)) (mask25 : Nat) : W :=
  let rec go (idx : Nat) : List (Nat × Nat) → W
    | [] => 0
    | (pt, pf) :: rest =>
      let acc := go (idx + 1) rest
      let tBit : W := if mask25.testBit pt then (1#96 <<< (48 + idx)) else 0
      let fBit : W := if mask25.testBit pf then (1#96 <<< idx) else 0
      acc ||| tBit ||| fBit
  go 0 ps

def row25 (r : Nat) : Nat :=
  (List.range 5).foldl (fun acc i => if r.testBit i then acc ||| (31 <<< (5 * i)) else acc) 0

def col25 (c : Nat) : Nat :=
  (List.range 5).foldl (fun acc j => if c.testBit j then acc ||| (1082401 <<< j) else acc) 0

theorem row25_testBit :
    ∀ r : Fin 32, ∀ k : Fin 25, (row25 r.val).testBit k.val = r.val.testBit (k.val / 5) := by
  decide +kernel

theorem col25_testBit :
    ∀ c : Fin 32, ∀ k : Fin 25, (col25 c.val).testBit k.val = c.val.testBit (k.val % 5) := by
  decide +kernel

def rowTable : List W := (List.range 32).map (fun r => packList pairsTF (row25 r))
def colTable : List W := (List.range 32).map (fun c => packList pairsTF (col25 c))

def nonTrivList : List W :=
  ((List.range 30).map (fun d => rowTable.getD (d + 1) 0)) ++
  ((List.range 30).map (fun d => colTable.getD (d + 1) 0))

set_option maxRecDepth 200000 in
theorem row_inj : ∀ i j : Fin 30,
    rowTable.getD (i.val + 1) 0 = rowTable.getD (j.val + 1) 0 → i = j := by decide +kernel

set_option maxRecDepth 200000 in
theorem col_inj : ∀ i j : Fin 30,
    colTable.getD (i.val + 1) 0 = colTable.getD (j.val + 1) 0 → i = j := by decide +kernel

set_option maxRecDepth 200000 in
theorem row_col_disj : ∀ i j : Fin 30,
    rowTable.getD (i.val + 1) 0 ≠ colTable.getD (j.val + 1) 0 := by decide +kernel

theorem rowTable_zero : rowTable.getD 0 0 = 0 := by decide +kernel
theorem rowTable_all : rowTable.getD 31 0 = -1 := by decide +kernel
theorem colTable_zero : colTable.getD 0 0 = 0 := by decide +kernel
theorem colTable_all : colTable.getD 31 0 = -1 := by decide +kernel
theorem goal_ne_zero : goal ≠ 0 := by decide
theorem goal_ne_all : goal ≠ -1 := by decide

lemma packList_go_getLsbD (ps : List (Nat × Nat)) (mask25 : Nat) (idx j : Nat) (hj : j < 96)
    (hlen : idx + ps.length ≤ 48) :
    (packList.go mask25 idx ps).getLsbD j =
      if j < 48 then
        if idx ≤ j ∧ j < idx + ps.length then
          mask25.testBit (ps.getD (j - idx) (0, 0)).2
        else false
      else
        if idx ≤ j - 48 ∧ j - 48 < idx + ps.length then
          mask25.testBit (ps.getD (j - 48 - idx) (0, 0)).1
        else false := by
  induction ps generalizing idx with
  | nil =>
    simp only [packList.go, List.length_nil, Nat.add_zero]
    by_cases h48 : j < 48
    · have hnot : ¬ (idx ≤ j ∧ j < idx) := by omega
      simp [h48, hnot]
    · have hnot : ¬ (idx ≤ j - 48 ∧ j - 48 < idx) := by omega
      simp [h48, hnot]
  | cons p rest ih =>
    rcases p with ⟨pt, pf⟩
    simp only [packList.go]
    have hlen' : idx + 1 + rest.length ≤ 48 := by simp only [List.length_cons] at hlen; omega
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, ih (idx + 1) hlen']
    have hshift : ∀ (b : Bool) (pos : Nat),
        (if b then (1#96 <<< pos) else (0 : W)).getLsbD j = (b && decide (j = pos)) := by
      intro b pos
      cases b with
      | false => simp
      | true =>
        simp only [Bool.true_and, ite_true]
        rw [BitVec.getLsbD_shiftLeft]
        by_cases hjp : j < pos
        · simp [hjp, show j ≠ pos by omega]
        · simp only [hj, decide_true, Bool.true_and]
          by_cases heq : j = pos
          · subst heq; simp
          · have hlt : (1 : Nat) < 2 ^ (j - pos) := Nat.one_lt_pow (by omega) (by decide)
            have htb : ((1#96 : W).getLsbD (j - pos)) = false := by
              change Nat.testBit (1#96 : W).toNat (j - pos) = false
              have hto : (1#96 : W).toNat = 1 := rfl
              rw [hto]
              exact Nat.testBit_eq_false_of_lt hlt
            simp [htb, heq]
    rw [hshift (mask25.testBit pt) (48 + idx), hshift (mask25.testBit pf) idx]
    by_cases h48 : j < 48
    · have hne1 : ¬ (j = 48 + idx) := by omega
      simp only [h48, ite_true, hne1, decide_false, Bool.and_false, Bool.or_false]
      by_cases hmem : j = idx
      · subst hmem; simp
      · have hne2 : decide (j = idx) = false := decide_eq_false hmem
        simp only [hne2, Bool.and_false, Bool.or_false, List.length_cons]
        rcases Nat.lt_or_ge j idx with hlt | hge
        · have h1 : ¬ (idx ≤ j ∧ j < idx + (rest.length + 1)) := by omega
          have h2 : ¬ (idx + 1 ≤ j ∧ j < idx + 1 + rest.length) := by omega
          simp only [h1, h2, ite_false]
        · have hge1 : idx + 1 ≤ j := by omega
          by_cases hup : j < idx + (rest.length + 1)
          · have h1 : idx ≤ j ∧ j < idx + (rest.length + 1) := ⟨hge, hup⟩
            have h2 : idx + 1 ≤ j ∧ j < idx + 1 + rest.length := ⟨hge1, by omega⟩
            have hsub : j - idx = (j - (idx + 1)) + 1 := by omega
            simp only [h1, h2, hsub]
            rfl
          · have h1 : ¬ (idx ≤ j ∧ j < idx + (rest.length + 1)) := by omega
            have h2 : ¬ (idx + 1 ≤ j ∧ j < idx + 1 + rest.length) := by omega
            simp only [h1, h2, ite_false]
    · have hne2 : ¬ (j = idx) := by omega
      simp only [h48, ite_false, hne2, decide_false, Bool.and_false, Bool.or_false]
      by_cases hmem : j = 48 + idx
      · subst hmem
        have hsub : 48 + idx - 48 - idx = 0 := by omega
        rw [hsub]
        simp
      · have hne1 : decide (j = 48 + idx) = false := decide_eq_false hmem
        simp only [hne1, Bool.and_false, Bool.or_false, List.length_cons]
        have hne_sub : j - 48 ≠ idx := by omega
        rcases Nat.lt_or_ge (j - 48) idx with hlt | hge
        · have h1 : ¬ (idx ≤ j - 48 ∧ j - 48 < idx + (rest.length + 1)) := by omega
          have h2 : ¬ (idx + 1 ≤ j - 48 ∧ j - 48 < idx + 1 + rest.length) := by omega
          simp only [h1, h2, ite_false]
        · have hge1 : idx + 1 ≤ j - 48 := by omega
          by_cases hup : j - 48 < idx + (rest.length + 1)
          · have h1 : idx ≤ j - 48 ∧ j - 48 < idx + (rest.length + 1) := ⟨hge, hup⟩
            have h2 : idx + 1 ≤ j - 48 ∧ j - 48 < idx + 1 + rest.length := ⟨hge1, by omega⟩
            have hsub : j - 48 - idx = (j - 48 - (idx + 1)) + 1 := by omega
            simp only [h1, h2, hsub]
            rfl
          · have h1 : ¬ (idx ≤ j - 48 ∧ j - 48 < idx + (rest.length + 1)) := by omega
            have h2 : ¬ (idx + 1 ≤ j - 48 ∧ j - 48 < idx + 1 + rest.length) := by omega
            simp only [h1, h2, ite_false]

lemma packList_getLsbD (mask25 : Nat) (j : Nat) (hj : j < 96) :
    (packList pairsTF mask25).getLsbD j =
      if j < 48 then mask25.testBit (pairsTF.getD j (0, 0)).2
      else mask25.testBit (pairsTF.getD (j - 48) (0, 0)).1 := by
  unfold packList
  rw [packList_go_getLsbD pairsTF mask25 0 j hj (by rw [pairsTF_len]), pairsTF_len]
  by_cases h : j < 48
  · simp [h]
  · have h2 : j - 48 < 48 := by omega
    simp [h, h2]

abbrev U := Fin 5 × Fin 5

def cell (k : Nat) : U :=
  (⟨(k / 5) % 5, Nat.mod_lt _ (by decide)⟩, ⟨k % 5, Nat.mod_lt _ (by decide)⟩)

lemma cell_val (k : Nat) (hk : k < 25) :
    5 * (cell k).1.val + (cell k).2.val = k ∧ (cell k).1.val = k / 5 ∧ (cell k).2.val = k % 5 := by
  have hdiv : k / 5 < 5 := by omega
  simp [cell, Nat.mod_eq_of_lt hdiv]
  omega

def setNatAux (P : Nat → Bool) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => setNatAux P k (if P k then acc ||| (1 <<< k) else acc)

lemma setNatAux_testBit (P : Nat → Bool) (n acc k : Nat) :
    (setNatAux P n acc).testBit k = ((k < n && P k) || acc.testBit k) := by
  induction n generalizing acc with
  | zero => simp [setNatAux]
  | succ n ih =>
    simp only [setNatAux]
    rw [ih]
    by_cases hkn : k < n
    · have hkn1 : k < n + 1 := by omega
      split_ifs with hP
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        simp [hkn, hkn1, show ¬ (n ≤ k) by omega]
      · simp [hkn, hkn1]
    · by_cases hkeq : k = n
      · subst hkeq
        have hlt : k < k + 1 := by omega
        split_ifs with hP
        · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          simp [hlt, hP]
        · simp [hlt, hP]
      · have hgt : ¬ (k < n + 1) := by omega
        split_ifs with hP
        · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          have h1 : (1 : Nat) < 2 ^ (k - n) := Nat.one_lt_pow (by omega) (by decide)
          simp [hkn, hgt, Nat.testBit_eq_false_of_lt h1]
        · simp [hkn, hgt]

lemma setNatAux_lt_pow (P : Nat → Bool) (m n acc : Nat) (hnm : n ≤ m) (hacc : acc < 2 ^ m) :
    setNatAux P n acc < 2 ^ m := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    simp only [setNatAux]
    have hnext : (if P n = true then acc ||| 1 <<< n else acc) < 2 ^ m := by
      split_ifs
      · apply Nat.or_lt_two_pow hacc
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      · exact hacc
    exact ih _ (by omega) hnext

open Classical in
noncomputable def enc25 (S : Set U) : Nat :=
  setNatAux (fun k => decide (cell k ∈ S)) 25 0

lemma enc25_testBit (S : Set U) (k : Nat) (hk : k < 25) :
    (enc25 S).testBit k = @decide (cell k ∈ S) (Classical.propDecidable _) := by
  unfold enc25
  rw [setNatAux_testBit]
  simp [hk]

open Classical in
noncomputable def pack (S : Set U) : W := packList pairsTF (enc25 S)

lemma pairsTF_getD_mem (i : Nat) (hi : i < 48) :
    pairsTF.getD i (0, 0) ∈ pairsTF := by
  have hlt : i < pairsTF.length := pairsTF_len ▸ hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

lemma pack_getLsbD (S : Set U) (j : Nat) (hj : j < 96) :
    (pack S).getLsbD j =
      if j < 48 then @decide (cell (pairsTF.getD j (0, 0)).2 ∈ S) (Classical.propDecidable _)
      else @decide (cell (pairsTF.getD (j - 48) (0, 0)).1 ∈ S) (Classical.propDecidable _) := by
  unfold pack
  rw [packList_getLsbD _ j hj]
  have hs := List.all_eq_true.mp pairsTF_sound
  by_cases h48 : j < 48
  · have hm := hs _ (pairsTF_getD_mem j h48)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    simp only [h48, ite_true]
    exact enc25_testBit _ _ hm.1.1.2
  · have hlt48 : j - 48 < 48 := by omega
    have hm := hs _ (pairsTF_getD_mem (j - 48) hlt48)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    simp only [h48, ite_false]
    exact enc25_testBit _ _ hm.1.1.1

lemma pack_inter (X Y : Set U) : pack (X ∩ Y) = pack X &&& pack Y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, pack_getLsbD _ j hj, pack_getLsbD _ j hj, pack_getLsbD _ j hj]
  by_cases h48 : j < 48
  · simp only [h48, ite_true]
    let c := cell (pairsTF.getD j (0, 0)).2
    change @decide (c ∈ X ∩ Y) (Classical.propDecidable _) = (@decide (c ∈ X) (Classical.propDecidable _) && @decide (c ∈ Y) (Classical.propDecidable _))
    by_cases h1 : c ∈ X <;> by_cases h2 : c ∈ Y <;>
      simp [Set.mem_inter_iff, h1, h2]
  · simp only [h48, ite_false]
    let c := cell (pairsTF.getD (j - 48) (0, 0)).1
    change @decide (c ∈ X ∩ Y) (Classical.propDecidable _) = (@decide (c ∈ X) (Classical.propDecidable _) && @decide (c ∈ Y) (Classical.propDecidable _))
    by_cases h1 : c ∈ X <;> by_cases h2 : c ∈ Y <;>
      simp [Set.mem_inter_iff, h1, h2]

lemma pack_union (X Y : Set U) : pack (X ∪ Y) = pack X ||| pack Y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_or, pack_getLsbD _ j hj, pack_getLsbD _ j hj, pack_getLsbD _ j hj]
  by_cases h48 : j < 48
  · simp only [h48, ite_true]
    let c := cell (pairsTF.getD j (0, 0)).2
    change @decide (c ∈ X ∪ Y) (Classical.propDecidable _) = (@decide (c ∈ X) (Classical.propDecidable _) || @decide (c ∈ Y) (Classical.propDecidable _))
    by_cases h1 : c ∈ X <;> by_cases h2 : c ∈ Y <;>
      simp [Set.mem_union, h1, h2]
  · simp only [h48, ite_false]
    let c := cell (pairsTF.getD (j - 48) (0, 0)).1
    change @decide (c ∈ X ∪ Y) (Classical.propDecidable _) = (@decide (c ∈ X) (Classical.propDecidable _) || @decide (c ∈ Y) (Classical.propDecidable _))
    by_cases h1 : c ∈ X <;> by_cases h2 : c ∈ Y <;>
      simp [Set.mem_union, h1, h2]

def T_set : Set U := {p | Nat.testBit T_num (5 * p.1.val + p.2.val) = true}

lemma pack_T : pack T_set = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [pack_getLsbD _ j hj]
  have hs := List.all_eq_true.mp pairsTF_sound
  by_cases h48 : j < 48
  · have hm := hs _ (pairsTF_getD_mem j h48)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨_, hlt2⟩, _⟩, hfb⟩ := hm
    have hf : T_num.testBit (pairsTF.getD j (0, 0)).2 = false := by revert hfb; cases T_num.testBit (pairsTF.getD j (0, 0)).2 <;> simp
    have hv := (cell_val _ hlt2).1
    have hg : goal.getLsbD j = false := by
      dsimp only [goal]
      rw [BitVec.getLsbD_append]
      simp [h48]
    rw [hg]; simp only [h48, ite_true]
    have hnot : cell (pairsTF.getD j (0, 0)).2 ∉ T_set := by
      simp only [T_set, Set.mem_ofPred_eq, hv, hf]; decide
    simp only [hnot, decide_false]
  · have hlt48 : j - 48 < 48 := by omega
    have hm := hs _ (pairsTF_getD_mem (j - 48) hlt48)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨hlt1, _⟩, ht⟩, _⟩ := hm
    have hv := (cell_val _ hlt1).1
    have hneg48 : ∀ i : Fin 48, ((-1 : H)).getLsbD i.val = true := by decide
    have hg : goal.getLsbD j = true := by
      dsimp only [goal]
      rw [BitVec.getLsbD_append]
      simpa [h48] using hneg48 ⟨j - 48, hlt48⟩
    rw [hg]; simp only [h48, ite_false]
    have hmem : cell (pairsTF.getD (j - 48) (0, 0)).1 ∈ T_set := by
      simp only [T_set, Set.mem_ofPred_eq, hv, ht]
    simp only [hmem, decide_true]

open Classical in
noncomputable def mask5 (a : Set (Fin 5)) : Nat :=
  setNatAux (fun i => if hi : i < 5 then decide (⟨i, hi⟩ ∈ a) else false) 5 0

lemma mask5_lt (a : Set (Fin 5)) : mask5 a < 32 := by
  unfold mask5
  exact setNatAux_lt_pow _ 5 5 0 le_rfl (by decide)

lemma mask5_testBit (a : Set (Fin 5)) (i : Fin 5) :
    (mask5 a).testBit i.val = @decide (i ∈ a) (Classical.propDecidable _) := by
  unfold mask5
  rw [setNatAux_testBit]
  simp [i.isLt]

lemma rowTable_getD (r : Nat) (hr : r < 32) :
    rowTable.getD r 0 = packList pairsTF (row25 r) := by
  simp [rowTable, List.getD_eq_getElem?_getD, hr]

lemma colTable_getD (c : Nat) (hc : c < 32) :
    colTable.getD c 0 = packList pairsTF (col25 c) := by
  simp [colTable, List.getD_eq_getElem?_getD, hc]

lemma pack_row (a : Set (Fin 5)) :
    pack {p : U | p.1 ∈ a} = rowTable.getD (mask5 a) 0 := by
  have hr := mask5_lt a
  rw [rowTable_getD _ hr]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [pack_getLsbD _ j hj, packList_getLsbD _ j hj]
  have hs := List.all_eq_true.mp pairsTF_sound
  by_cases h48 : j < 48
  · have hm := hs _ (pairsTF_getD_mem j h48)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    have hlt2 := hm.1.1.2
    have hv := (cell_val _ hlt2).2.1
    have htb := row25_testBit ⟨mask5 a, hr⟩ ⟨_, hlt2⟩
    have hm5 := (mask5_testBit a (cell (pairsTF.getD j (0, 0)).2).1).symm
    simp only [h48, ite_true]; rw [htb, ← hv]
    simpa [Set.mem_ofPred_eq] using hm5
  · have hlt48 : j - 48 < 48 := by omega
    have hm := hs _ (pairsTF_getD_mem (j - 48) hlt48)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    have hlt1 := hm.1.1.1
    have hv := (cell_val _ hlt1).2.1
    have htb := row25_testBit ⟨mask5 a, hr⟩ ⟨_, hlt1⟩
    have hm5 := (mask5_testBit a (cell (pairsTF.getD (j - 48) (0, 0)).1).1).symm
    simp only [h48, ite_false]; rw [htb, ← hv]
    simpa [Set.mem_ofPred_eq] using hm5

lemma pack_col (a : Set (Fin 5)) :
    pack {p : U | p.2 ∈ a} = colTable.getD (mask5 a) 0 := by
  have hc := mask5_lt a
  rw [colTable_getD _ hc]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [pack_getLsbD _ j hj, packList_getLsbD _ j hj]
  have hs := List.all_eq_true.mp pairsTF_sound
  by_cases h48 : j < 48
  · have hm := hs _ (pairsTF_getD_mem j h48)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    have hlt2 := hm.1.1.2
    have hv := (cell_val _ hlt2).2.2
    have htb := col25_testBit ⟨mask5 a, hc⟩ ⟨_, hlt2⟩
    have hm5 := (mask5_testBit a (cell (pairsTF.getD j (0, 0)).2).2).symm
    simp only [h48, ite_true]; rw [htb, ← hv]
    simpa [Set.mem_ofPred_eq] using hm5
  · have hlt48 : j - 48 < 48 := by omega
    have hm := hs _ (pairsTF_getD_mem (j - 48) hlt48)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    have hlt1 := hm.1.1.1
    have hv := (cell_val _ hlt1).2.2
    have htb := col25_testBit ⟨mask5 a, hc⟩ ⟨_, hlt1⟩
    have hm5 := (mask5_testBit a (cell (pairsTF.getD (j - 48) (0, 0)).1).2).symm
    simp only [h48, ite_false]; rw [htb, ← hv]
    simpa [Set.mem_ofPred_eq] using hm5

def setStep (A : Set (Set U)) (g : Set U × Set U × Bool) : Set (Set U) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

def setBase : Set (Set U) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

def stepW (A : Set W) (g : W × W × Bool) : Set W :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 &&& g.2.1 else g.1 ||| g.2.1)}

def nonTrivW : Finset W := nonTrivList.toFinset

def freeW : Set W := {w | w = 0 ∨ w = -1 ∨ w ∈ nonTrivW}

lemma rowTable_mem_free (r : Nat) (hr : r < 32) : rowTable.getD r 0 ∈ freeW := by
  by_cases h0 : r = 0
  · subst h0; left; exact rowTable_zero
  · by_cases h31 : r = 31
    · subst h31; right; left; exact rowTable_all
    · right; right
      have hr1 : 1 ≤ r ∧ r ≤ 30 := by omega
      refine List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨r - 1, ?_, ?_⟩))
      · simp; omega
      · congr 1; omega

lemma colTable_mem_free (c : Nat) (hc : c < 32) : colTable.getD c 0 ∈ freeW := by
  by_cases h0 : c = 0
  · subst h0; left; exact colTable_zero
  · by_cases h31 : c = 31
    · subst h31; right; left; exact colTable_all
    · right; right
      have hc1 : 1 ≤ c ∧ c ≤ 30 := by omega
      refine List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨c - 1, ?_, ?_⟩))
      · simp; omega
      · congr 1; omega

lemma pack_foldl (gs : List (Set U × Set U × Bool)) (A : Set (Set U)) (B : Set W)
    (hAB : ∀ X ∈ A, pack X ∈ B) (X : Set U) (hX : X ∈ gs.foldl setStep A) :
    pack X ∈ (gs.map (fun g => (pack g.1, pack g.2.1, g.2.2))).foldl stepW B := by
  induction gs generalizing A B with
  | nil => exact hAB X hX
  | cons g gs ih =>
    apply ih (setStep A g) (stepW B (pack g.1, pack g.2.1, g.2.2)) _ hX
    intro Y hY
    rcases hY with hYA | ⟨h1, h2, rfl⟩
    · exact Or.inl (hAB Y hYA)
    · refine Or.inr ⟨hAB _ h1, hAB _ h2, ?_⟩
      cases g.2.2
      · simp [pack_union]
      · simp [pack_inter]

def build : Nat → Finset W → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
    ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ basicOps a b, build k (insert z av)

def live : Nat → Finset W → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ basicOps a b, z ∉ s ∧
      ∃ rest : Finset W, s = insert a (insert b rest) ∧ live k (insert z rest)

def represents (av : Finset W) (A : Set W) : Prop :=
  ∀ u ∈ A, u = 0 ∨ u = -1 ∨ u ∈ av

lemma neg_one_eq_allOnes : (-1 : W) = BitVec.allOnes 96 := rfl

private lemma bv96_all_or (x : W) : (-1 : W) ||| x = -1 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [BitVec.getLsbD_or]
  have h : ((-1 : W)).getLsbD j = true := (by decide : ∀ i : Fin 96, ((-1 : W)).getLsbD i.val = true) ⟨j, hj⟩
  rw [h]; rfl

private lemma bv96_or_all (x : W) : x ||| (-1 : W) = -1 := by rw [BitVec.or_comm, bv96_all_or]

private lemma bv96_all_and (x : W) : (-1 : W) &&& x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [BitVec.getLsbD_and]
  have h : ((-1 : W)).getLsbD j = true := (by decide : ∀ i : Fin 96, ((-1 : W)).getLsbD i.val = true) ⟨j, hj⟩
  rw [h]; simp

private lemma bv96_and_all (x : W) : x &&& (-1 : W) = x := by rw [BitVec.and_comm, bv96_all_and]

lemma foldl_build (gs : List (W × W × Bool)) (A : Set W) (av : Finset W)
    (hrep : represents av A) (hg : goal ∈ gs.foldl stepW A) :
    build gs.length av := by
  induction gs generalizing A av with
  | nil =>
    rcases hrep goal hg with h0 | h1 | hm
    · exact absurd h0 goal_ne_zero
    · exact absurd h1 goal_ne_all
    · exact hm
  | cons g gs ih =>
    rcases g with ⟨x, y, b⟩
    simp only [List.foldl_cons, List.length_cons] at hg ⊢
    by_cases hact : x ∈ A ∧ y ∈ A
    · let z : W := if b then x &&& y else x ||| y
      have rep_same (hz : z = 0 ∨ z = -1 ∨ z ∈ av) : represents av (stepW A (x, y, b)) := by
        intro u hu
        rcases hu with huA | ⟨_, _, rfl⟩
        · exact hrep u huA
        · exact hz
      rcases hrep x hact.1 with rfl | rfl | hxav
      · apply Or.inl (ih (stepW A (0, y, b)) av (rep_same _) hg)
        cases b
        · rcases hrep y hact.2 with rfl | rfl | hyav
          · left; simp [z]
          · right; left; simp [z]
          · right; right; simp [z, hyav]
        · left; simp [z]
      · apply Or.inl (ih (stepW A (-1, y, b)) av (rep_same _) hg)
        cases b
        · right; left; exact bv96_all_or y
        · rcases hrep y hact.2 with rfl | rfl | hyav
          · left; simp [z]
          · right; left; simp [z]
          · right; right; dsimp only [z]; simp only [bv96_all_and, ite_true]; exact hyav
      · rcases hrep y hact.2 with rfl | rfl | hyav
        · apply Or.inl (ih (stepW A (x, 0, b)) av (rep_same _) hg)
          cases b
          · right; right; simp [z, hxav]
          · left; simp [z]
        · apply Or.inl (ih (stepW A (x, -1, b)) av (rep_same _) hg)
          cases b
          · right; left; exact bv96_or_all x
          · right; right; dsimp only [z]; simp only [bv96_and_all, ite_true]; exact hxav
        · by_cases heq : x = y
          · apply Or.inl (ih (stepW A (x, y, b)) av (rep_same _) hg)
            subst heq
            cases b <;> simp [z, hxav]
          · refine Or.inr ⟨x, hxav, y, hyav, heq, z, ?_, ih (stepW A (x, y, b)) (insert z av) ?_ hg⟩
            · cases b <;> simp [z, basicOps, ops]
            · intro u hu
              rcases hu with huA | ⟨_, _, rfl⟩
              · rcases hrep u huA with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Finset.mem_insert_of_mem h))
              · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    · apply Or.inl (ih (stepW A (x, y, b)) av _ hg)
      intro u hu
      rcases hu with huA | ⟨h1, h2, _⟩
      · exact hrep u huA
      · exact absurd ⟨h1, h2⟩ hact

theorem compress {k : Nat} {av : Finset W} (h : build k av) :
    ∃ s ⊆ av, live k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : Nat} {s : Finset W} (h : live k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates (D : W → Prop) (hd : D goal)
    (hops : ∀ a b, ∀ z ∈ basicOps a b, D z → D a ∨ D b)
    {k : Nat} {s : Finset W} (h : live k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {k : Nat} {s : Finset W} (h : live (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ basicOps a b, z ∉ s ∧
      ∃ rest : Finset W, s = insert a (insert b rest) ∧ live k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

def differs2 (i1 i2 : Fin 48) (w : W) : Prop :=
  w.getLsbD (48 + i1.val) = true ∧ w.getLsbD i2.val = false

theorem ops_differs2 (i1 i2 : Fin 48) (a b z : W) (hz : z ∈ basicOps a b)
    (hd : differs2 i1 i2 z) : differs2 i1 i2 a ∨ differs2 i1 i2 b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs2 at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (48 + i1.val) <;> cases a.getLsbD i2.val <;>
    cases b.getLsbD (48 + i1.val) <;> cases b.getLsbD i2.val <;> simp

theorem goal_differs2 (i1 i2 : Fin 48) : differs2 i1 i2 goal := by
  dsimp only [differs2]
  rw [show goal = (-1 : H) ++ (0 : H) from rfl, BitVec.getLsbD_append, BitVec.getLsbD_append]
  have h1 : ¬ (48 + i1.val < 48) := by omega
  have h2 : i2.val < 48 := i2.isLt
  have hneg48 : ∀ i : Fin 48, ((-1 : H)).getLsbD i.val = true := by decide
  simpa [h1, h2] using hneg48 i1

def differs (i : Fin 48) (w : W) : Prop := differs2 i i w

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev WS := List (W × H)
def cuts (ws : WS) : H := ws.foldr (fun p v => p.2 ||| v) 0

def pairSW (ws : List W) : WS := ws.map (fun w => (w, sep w))

lemma cuts_spec (ws : List W) (i : Fin 48) :
    (cuts (pairSW ws)).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts, pairSW]
  | cons a rest ih =>
    change (sep a ||| cuts (pairSW rest)).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 96 := by omega
    simp [sep, i.isLt, differs, differs2, hi, Nat.add_comm]

theorem cuts_full {k : Nat} {ws : List W} (h : live k ws.toFinset) :
    cuts (pairSW ws) = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs2 ⟨j, hj⟩ ⟨j, hj⟩)
    (ops_differs2 ⟨j, hj⟩ ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts (pairSW ws))[j] = (BitVec.allOnes 48)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) :=
  [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws : List W} {a b : W} {r : List W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v; simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def notIn (w : W) (a b : W) (r : WS) : Bool :=
  w != a && w != b && !r.any (fun p => p.1 == w)

def step0 (w : W) (a b : W × H) (r : WS) (base : H) (next : WS → Bool) : Bool :=
  let sw := sep w
  (sw ||| base == -1) && notIn w a.1 b.1 r && next ((w, sw) :: r)

def opt0 : Nat → WS → Bool
  | 0, ws => match ws with | [(w, _)] => w == goal | _ => false
  | 1, ws => match ws with | [(w, _)] => w == goal | [(a, _), (b, _)] => (a &&& b == goal) || (a ||| b == goal) | _ => false
  | k + 1, ws =>
    (match ws with | [(w, _)] => w == goal | _ => false) ||
    (pairs ws).any (fun (a, b, r) =>
      let base := cuts r
      step0 (a.1 &&& b.1) a b r base (opt0 k) ||
      step0 (a.1 ||| b.1) a b r base (opt0 k))

def stepGen (w : W) (a b : W × H) (r : WS) (base : H) (extra : Nat) (next : Nat → WS → Bool) : Bool :=
  let sw := sep w
  let v := sw ||| base
  if (v == -1) || (extra != 0 && ((v ||| a.2 == -1) || (v ||| b.2 == -1))) ||
     (extra ≥ 2 && (v ||| a.2 ||| b.2 == -1)) then
    notIn w a.1 b.1 r &&
    (((v == -1) && next extra ((w, sw) :: r)) ||
     ((extra != 0) && (((v ||| a.2 == -1) && next (extra - 1) ((w, sw) :: a :: r)) ||
                        ((v ||| b.2 == -1) && next (extra - 1) ((w, sw) :: b :: r)))) ||
     ((extra ≥ 2) && (v ||| a.2 ||| b.2 == -1) && next (extra - 2) ((w, sw) :: a :: b :: r)))
  else false

def optimized : Nat → Nat → WS → Bool
  | 0, _, ws => match ws with | [(w, _)] => w == goal | _ => false
  | k + 1, 0, ws => opt0 (k + 1) ws
  | k + 1, extra, ws =>
    (match ws with | [(w, _)] => w == goal | _ => false) ||
    (pairs ws).any (fun (a, b, r) =>
      let base := cuts r
      stepGen (a.1 &&& b.1) a b r base extra (optimized k) ||
      stepGen (a.1 ||| b.1) a b r base extra (optimized k))

lemma singles_map {α β : Type} (f : α → β) {a : α} {r ws : List α}
    (h : (a, r) ∈ singles ws) : (f a, r.map f) ∈ singles (ws.map f) := by
  induction ws generalizing r with
  | nil => simp [singles] at h
  | cons x xs ih =>
    simp only [singles, List.mem_cons, List.mem_map, List.map_cons] at h ⊢
    rcases h with h1 | ⟨⟨b, bs⟩, hm, h2⟩
    · left; simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨hxa, hxsr⟩; rw [hxa, hxsr]
    · right; simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨hba, hbr⟩; rw [hba] at hm; exact ⟨(f a, bs.map f), ih hm, by rw [← hbr]; rfl⟩

lemma pairs_map {α β : Type} (f : α → β) {a b : α} {r ws : List α}
    (h : (a, b, r) ∈ pairs ws) : (f a, f b, r.map f) ∈ pairs (ws.map f) := by
  induction ws generalizing r with
  | nil => simp [pairs] at h
  | cons x xs ih =>
    simp only [pairs, List.mem_append, List.mem_map, List.map_cons] at h ⊢
    rcases h with ⟨⟨b', bs'⟩, hm, h1⟩ | ⟨⟨b', c', bs'⟩, hm, h1⟩
    · left; simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨hxa, hbb, hbr⟩
      rw [hbb, hbr] at hm; exact ⟨(f b, r.map f), singles_map f hm, by rw [hxa]⟩
    · right; simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨hba, hcb, hbr⟩
      rw [hba, hcb] at hm; exact ⟨(f a, f b, bs'.map f), ih hm, by rw [← hbr]; rfl⟩

lemma pairs_pairSW {a b : W} {r ws : List W} (h : (a, b, r) ∈ pairs ws) :
    ((a, sep a), (b, sep b), pairSW r) ∈ pairs (pairSW ws) :=
  pairs_map (fun w => (w, sep w)) h

lemma notIn_sound {z a b : W} {r : List W} (hz : z ≠ a) (hzb : z ≠ b) (hzr : z ∉ r) :
    notIn z a b (pairSW r) = true := by
  simp only [notIn, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.any_eq_false, pairSW,
    List.mem_map, beq_iff_eq]
  refine ⟨⟨hz, hzb⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩ hzw
  exact hzr (hzw ▸ hw)

private lemma opt0_step (k : Nat) (ws : WS) :
    opt0 (k + 2) ws =
      ((match ws with | [(w, _)] => w == goal | _ => false) ||
       (pairs ws).any (fun (a, b, r) =>
         let base := cuts r
         step0 (a.1 &&& b.1) a b r base (opt0 (k + 1)) ||
         step0 (a.1 ||| b.1) a b r base (opt0 (k + 1)))) := rfl

private lemma optimized_step (k e : Nat) (ws : WS) :
    optimized (k + 1) (e + 1) ws =
      ((match ws with | [(w, _)] => w == goal | _ => false) ||
       (pairs ws).any (fun (a, b, r) =>
         let base := cuts r
         stepGen (a.1 &&& b.1) a b r base (e + 1) (optimized k) ||
         stepGen (a.1 ||| b.1) a b r base (e + 1) (optimized k))) := rfl

lemma opt0_1_complete {ws : List W} (hn : ws.Nodup) (h : live 1 ws.toFinset) :
    opt0 1 (pairSW ws) = true := by
  rcases h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩
  · change ws.toFinset = {goal} at done
    have := singleton_list hn done
    subst this
    simp [opt0, pairSW]
  · change insert z rest = {goal} at tail
    have hzgoal : z = goal := by
      have : z ∈ ({goal} : Finset W) := tail ▸ Finset.mem_insert_self z rest
      exact Finset.mem_singleton.mp this
    subst hzgoal
    have hrest : rest = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have hxg : x ∈ ({goal} : Finset W) := tail ▸ Finset.mem_insert_of_mem hx
      have hxg' : x = goal := Finset.mem_singleton.mp hxg
      subst hxg'
      exact hout (hs ▸ by simp [hx])
    subst hrest
    have hcard : ws.length = 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]
      simp [hab]
    rcases ws with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hcard
    have hxy : x ≠ y := (List.nodup_cons.mp hn).1 |> fun h => by simpa using h
    have hmemx : x ∈ ({a, b} : Finset W) := by
      have : x ∈ insert a (insert b (∅ : Finset W)) := by rw [← hs]; simp
      simpa using this
    have hmemy : y ∈ ({a, b} : Finset W) := by
      have : y ∈ insert a (insert b (∅ : Finset W)) := by rw [← hs]; simp
      simpa using this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmemx hmemy
    simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
    simp only [opt0, pairSW, List.map_cons, List.map_nil, Bool.or_eq_true, beq_iff_eq]
    rcases hmemx with rfl | rfl <;> rcases hmemy with rfl | rfl
    · exact absurd rfl hxy
    · exact hz.imp Eq.symm Eq.symm
    · rcases hz with h | h
      · left; rw [BitVec.and_comm]; exact h.symm
      · right; rw [BitVec.or_comm]; exact h.symm
    · exact absurd rfl hxy

lemma opt0_complete (n : Nat) (ws : List W) (hn : ws.Nodup)
    (room : ws.length = n + 1) (h : live n ws.toFinset) :
    opt0 n (pairSW ws) = true := by
  induction n generalizing ws with
  | zero =>
    have := singleton_list hn h
    subst this
    simp [opt0, pairSW]
  | succ k ih =>
    cases k with
    | zero => exact opt0_1_complete hn h
    | succ k' =>
      let k := k' + 1
      rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
      · have := singleton_list hn done
        subst this
        simp [opt0, pairSW]
      · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
        have go {a b : W} (perm : ws.Perm (a :: b :: r))
            (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
            let base := cuts (pairSW r)
            step0 (a &&& b) (a, sep a) (b, sep b) (pairSW r) base (opt0 k) = true ∨
            step0 (a ||| b) (a, sep a) (b, sep b) (pairSW r) base (opt0 k) = true := by
          obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
          have hznew : z ∉ kept := by
            intro hu
            apply hout
            rw [hset]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
          have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
          have hl : live k (z :: kept).toFinset := by simpa [hfin] using tail
          have hc := live_card hl
          rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
          have len := perm.length_eq
          simp only [List.length_cons] at len
          have hkmem : kept = r ∨ kept = a :: r ∨ kept = b :: r ∨ kept = a :: b :: r := by
            simpa [keepChoices] using hk
          have hkept_r : kept = r := by
            rcases hkmem with hkept | hkept | hkept | hkept
            · exact hkept
            · rw [hkept] at hc; simp only [List.length_cons] at hc; omega
            · rw [hkept] at hc; simp only [List.length_cons] at hc; omega
            · rw [hkept] at hc; simp only [List.length_cons] at hc; omega
          rw [hkept_r] at hnd hl
          have hcuts : cuts (pairSW (z :: r)) = -1 := cuts_full hl
          have hz_not : z ≠ a ∧ z ≠ b ∧ z ∉ r := by
            have : z ∉ insert a (insert b r.toFinset) := by
              have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext v; simp [perm.mem_iff]
              rwa [← hbase]
            simpa using this
          have hni : notIn z a b (pairSW r) = true := notIn_sound hz_not.1 hz_not.2.1 hz_not.2.2
          have hrec := ih (z :: r) hnd (by simp; omega) hl
          simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hop
          rcases hop with rfl | rfl
          · left
            simp only [step0, Bool.and_eq_true, beq_iff_eq]
            refine ⟨⟨?_, hni⟩, hrec⟩
            simpa [cuts, pairSW] using hcuts
          · right
            simp only [step0, Bool.and_eq_true, beq_iff_eq]
            refine ⟨⟨?_, hni⟩, hrec⟩
            simpa [cuts, pairSW] using hcuts
        change opt0 (k' + 2) (pairSW ws) = true
        rw [opt0_step]
        simp only [Bool.or_eq_true, List.any_eq_true]
        right
        rcases hm with direct | swap
        · refine ⟨((a, sep a), (b, sep b), pairSW r), pairs_pairSW direct, ?_⟩
          exact go hp hs hz
        · refine ⟨((b, sep b), (a, sep a), pairSW r), pairs_pairSW swap, ?_⟩
          exact go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)

lemma stepGen_drop0 {w : W} {a b : W × H} {r : WS} {base : H} {extra : Nat}
    {next : Nat → WS → Bool}
    (hv : sep w ||| base = -1) (hni : notIn w a.1 b.1 r = true)
    (hn : next extra ((w, sep w) :: r) = true) :
    stepGen w a b r base extra next = true := by
  have h1 : (sep w ||| base == -1) = true := beq_iff_eq.mpr hv
  simp only [stepGen, h1, hni, hn, Bool.true_or, Bool.true_and, ite_true]

lemma stepGen_keepA {w : W} {a b : W × H} {r : WS} {base : H} {extra : Nat}
    {next : Nat → WS → Bool}
    (hv : sep w ||| base ||| a.2 = -1) (hni : notIn w a.1 b.1 r = true)
    (he : extra ≠ 0) (hn : next (extra - 1) ((w, sep w) :: a :: r) = true) :
    stepGen w a b r base extra next = true := by
  have h1 : (sep w ||| base ||| a.2 == -1) = true := beq_iff_eq.mpr hv
  have h2 : (extra != 0) = true := bne_iff_ne.mpr he
  simp only [stepGen, h1, h2, hni, hn, Bool.true_or, Bool.or_true, Bool.and_true, ite_true]

lemma stepGen_keepB {w : W} {a b : W × H} {r : WS} {base : H} {extra : Nat}
    {next : Nat → WS → Bool}
    (hv : sep w ||| base ||| b.2 = -1) (hni : notIn w a.1 b.1 r = true)
    (he : extra ≠ 0) (hn : next (extra - 1) ((w, sep w) :: b :: r) = true) :
    stepGen w a b r base extra next = true := by
  have h1 : (sep w ||| base ||| b.2 == -1) = true := beq_iff_eq.mpr hv
  have h2 : (extra != 0) = true := bne_iff_ne.mpr he
  simp only [stepGen, h1, h2, hni, hn, Bool.true_or, Bool.or_true, Bool.and_true, ite_true]

lemma stepGen_keepAB {w : W} {a b : W × H} {r : WS} {base : H} {extra : Nat}
    {next : Nat → WS → Bool}
    (hv : sep w ||| base ||| a.2 ||| b.2 = -1) (hni : notIn w a.1 b.1 r = true)
    (he : extra ≥ 2) (hn : next (extra - 2) ((w, sep w) :: a :: b :: r) = true) :
    stepGen w a b r base extra next = true := by
  have h1 : (sep w ||| base ||| a.2 ||| b.2 == -1) = true := beq_iff_eq.mpr hv
  have h2 : decide (extra ≥ 2) = true := decide_eq_true he
  simp only [stepGen, h1, h2, hni, hn, Bool.or_true, Bool.and_true, ite_true]

lemma optimized_complete (n : Nat) (ws : List W) (extra : Nat) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live n ws.toFinset) :
    optimized n extra (pairSW ws) = true := by
  induction n generalizing ws extra with
  | zero =>
    have := singleton_list hn h
    subst this
    simp [optimized, pairSW]
  | succ k ih =>
    cases extra with
    | zero => exact opt0_complete (k + 1) ws hn (by omega) h
    | succ extra' =>
      let extra := extra' + 1
      rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
      · have := singleton_list hn done
        subst this
        simp [optimized, pairSW]
      · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
        have go {a b : W} (perm : ws.Perm (a :: b :: r))
            (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
            let base := cuts (pairSW r)
            stepGen (a &&& b) (a, sep a) (b, sep b) (pairSW r) base extra (optimized k) = true ∨
            stepGen (a ||| b) (a, sep a) (b, sep b) (pairSW r) base extra (optimized k) = true := by
          obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
          have hznew : z ∉ kept := by
            intro hu
            apply hout
            rw [hset]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
          have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
          have hl : live k (z :: kept).toFinset := by simpa [hfin] using tail
          have hc := live_card hl
          rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
          have len := perm.length_eq
          simp only [List.length_cons] at len
          have hcuts := cuts_full hl
          have hrec := ih (z :: kept) (k - kept.length) hnd (by simp; omega) hl
          have hz_not : z ≠ a ∧ z ≠ b ∧ z ∉ r := by
            have : z ∉ insert a (insert b r.toFinset) := by
              have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext v; simp [perm.mem_iff]
              rwa [← hbase]
            simpa using this
          have hni : notIn z a b (pairSW r) = true := notIn_sound hz_not.1 hz_not.2.1 hz_not.2.2
          have hkmem : kept = r ∨ kept = a :: r ∨ kept = b :: r ∨ kept = a :: b :: r := by
            simpa [keepChoices] using hk
          have dispatch_z : stepGen z (a, sep a) (b, sep b) (pairSW r) (cuts (pairSW r)) extra (optimized k) = true := by
            rcases hkmem with hkept | hkept | hkept | hkept
            · rw [hkept] at hcuts hrec
              have hv : sep z ||| cuts (pairSW r) = -1 := by simpa [cuts, pairSW] using hcuts
              have hex : k - r.length = extra := by omega
              exact stepGen_drop0 hv hni (hex ▸ hrec)
            · rw [hkept] at hcuts hrec
              have hv : sep z ||| cuts (pairSW r) ||| sep a = -1 := by
                have hc2 : sep z ||| (sep a ||| cuts (pairSW r)) = -1 := by simpa [cuts, pairSW] using hcuts
                rw [← hc2]; ac_rfl
              have hex : k - (a :: r).length = extra - 1 := by simp; omega
              exact stepGen_keepA hv hni (by simp [extra]) (hex ▸ hrec)
            · rw [hkept] at hcuts hrec
              have hv : sep z ||| cuts (pairSW r) ||| sep b = -1 := by
                have hc2 : sep z ||| (sep b ||| cuts (pairSW r)) = -1 := by simpa [cuts, pairSW] using hcuts
                rw [← hc2]; ac_rfl
              have hex : k - (b :: r).length = extra - 1 := by simp; omega
              exact stepGen_keepB hv hni (by simp [extra]) (hex ▸ hrec)
            · rw [hkept] at hcuts hrec hc
              have hv : sep z ||| cuts (pairSW r) ||| sep a ||| sep b = -1 := by
                have hc2 : sep z ||| (sep a ||| (sep b ||| cuts (pairSW r))) = -1 := by
                  simpa [cuts, pairSW] using hcuts
                rw [← hc2]; ac_rfl
              have hex : k - (a :: b :: r).length = extra - 2 := by simp; omega
              have hge2 : extra ≥ 2 := by simp only [List.length_cons] at hc; omega
              exact stepGen_keepAB hv hni hge2 (hex ▸ hrec)
          simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hop
          rcases hop with rfl | rfl
          · exact Or.inl dispatch_z
          · exact Or.inr dispatch_z
        change optimized (k + 1) (extra' + 1) (pairSW ws) = true
        rw [optimized_step]
        simp only [Bool.or_eq_true, List.any_eq_true]
        right
        rcases hm with direct | swap
        · exact ⟨((a, sep a), (b, sep b), pairSW r), pairs_pairSW direct, go hp hs hz⟩
        · exact ⟨((b, sep b), (a, sep a), pairSW r), pairs_pairSW swap,
            go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def rowPairs : List (Nat × Nat) :=
  (List.range 5).flatMap fun i1 =>
    (List.range 5).flatMap fun i2 =>
      if (List.range 5).any (fun j => bitAt T_num i1 j && !bitAt T_num i2 j) then [(i1, i2)] else []

def colPairs : List (Nat × Nat) :=
  (List.range 5).flatMap fun j1 =>
    (List.range 5).flatMap fun j2 =>
      if (List.range 5).any (fun i => bitAt T_num i j1 && !bitAt T_num i j2) then [(j1, j2)] else []

def covers (m : Nat) (p : Nat × Nat) : Bool :=
  m.testBit p.1 && !m.testBit p.2

def allUncoveredCol (rs : List Nat) : List (Nat × Nat) :=
  (List.range 5).flatMap fun j1 => (List.range 5).flatMap fun j2 =>
    if (List.range 5).any (fun i1 => (List.range 5).any (fun i2 =>
      bitAt T_num i1 j1 && !bitAt T_num i2 j2 && !rs.any (fun r => r.testBit i1 && !r.testBit i2)))
    then [(j1, j2)] else []

def allUncoveredRow (cs : List Nat) : List (Nat × Nat) :=
  (List.range 5).flatMap fun i1 => (List.range 5).flatMap fun i2 =>
    if (List.range 5).any (fun j1 => (List.range 5).any (fun j2 =>
      bitAt T_num i1 j1 && !bitAt T_num i2 j2 && !cs.any (fun c => c.testBit j1 && !c.testBit j2)))
    then [(i1, i2)] else []

def searchCanon (k : Nat) (needed : List (Nat × Nat)) (banned : List (Nat × Nat × Nat))
    (minExtra : Nat) (acc : List Nat) (f : List Nat → Bool) : Bool :=
  match k with
  | 0 => if needed.isEmpty then f acc else true
  | k + 1 => match needed with
    | [] => f acc && (List.range (31 - minExtra)).all fun d =>
        let m := minExtra + d
        if acc.elem m || banned.any (fun (mp, ap, bp) => m ≤ mp && covers m (ap, bp)) then true
        else searchCanon k [] banned (m + 1) (m :: acc) f
    | p :: ps => (List.range 30).all fun d =>
        let m := d + 1
        if acc.elem m || !covers m p || banned.any (fun (mp, ap, bp) => m ≤ mp && covers m (ap, bp)) then true
        else searchCanon k (ps.filter (fun q => !covers m q)) ((m, p.1, p.2) :: banned) 1 (m :: acc) f

def checkBase (rs cs : List Nat) (rt ct : List W) : Bool :=
  let ws : WS := pairSW (rs.map (rt.getD · 0) ++ cs.map (ct.getD · 0))
  if ws.length == 7 then !opt0 6 ws
  else !optimized 6 (7 - ws.length) ws

def checkAll : Bool :=
  let rt := rowTable
  let ct := colTable
  let b1 := searchCanon 3 rowPairs [] 1 [] fun rs =>
    searchCanon (7 - rs.length) (allUncoveredCol rs) [] 1 [] fun cs =>
      checkBase rs cs rt ct
  let b2 := searchCanon 3 colPairs [] 1 [] fun cs =>
    searchCanon (7 - cs.length) (allUncoveredRow cs) [] 1 [] fun rs =>
      checkBase rs cs rt ct
  b1 && b2

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem checkAll_true : checkAll = true := by decide +kernel

lemma elem_eq_false_of_not_mem {a : Nat} {l : List Nat} (h : a ∉ l) : l.elem a = false := by
  by_cases he : l.elem a = true
  · exact absurd (List.mem_of_elem_eq_true he) h
  · exact Bool.eq_false_iff.mpr he

lemma searchCanon_sound (k : Nat) (needed : List (Nat × Nat)) (banned : List (Nat × Nat × Nat))
    (minExtra : Nat) (acc : List Nat) (f : List Nat → Bool)
    (S : Finset Nat)
    (hS_range : ∀ m ∈ S, 1 ≤ m ∧ m ≤ 30)
    (hacc_sub : ∀ m ∈ acc, m ∈ S)
    (hacc_nd : acc.Nodup)
    (hcard : (S \ acc.toFinset).card ≤ k)
    (hcov : ∀ p ∈ needed, ∃ m ∈ S, covers m p = true)
    (huncov : ∀ p ∈ needed, ∀ m ∈ acc, covers m p = false)
    (hban : ∀ m ∈ S, m ∉ acc → ∀ t ∈ banned, covers m (t.2.1, t.2.2) = true → t.1 < m)
    (hmin : needed = [] → ∀ m ∈ S, m ∉ acc → minExtra ≤ m)
    (hok : searchCanon k needed banned minExtra acc f = true) :
    ∃ xs : List Nat, xs.Nodup ∧ xs.toFinset = S ∧ f xs = true := by
  induction k generalizing needed banned minExtra acc with
  | zero =>
    have hempty : S \ acc.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hsub : S ⊆ acc.toFinset := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have heq : acc.toFinset = S := Finset.Subset.antisymm (fun m hm => hacc_sub m (List.mem_toFinset.mp hm)) hsub
    have hneed : needed = [] := by
      cases needed with
      | nil => rfl
      | cons p ps =>
        obtain ⟨m, hmS, hmc⟩ := hcov p (by simp)
        have hmacc : m ∈ acc := List.mem_toFinset.mp (heq ▸ hmS)
        have hf := huncov p (by simp) m hmacc
        rw [hmc] at hf
        exact absurd hf (by decide)
    simp only [searchCanon, hneed, List.isEmpty_nil, ite_true] at hok
    exact ⟨acc, hacc_nd, heq, hok⟩
  | succ k ih =>
    cases needed with
    | nil =>
      simp only [searchCanon, Bool.and_eq_true] at hok
      by_cases heq : S = acc.toFinset
      · exact ⟨acc, hacc_nd, heq.symm, hok.1⟩
      · have hne : (S \ acc.toFinset).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h0
          apply heq
          exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h0)
            (fun m hm => hacc_sub m (List.mem_toFinset.mp hm))
        let m0 := (S \ acc.toFinset).min' hne
        have hm0_diff : m0 ∈ S \ acc.toFinset := Finset.min'_mem _ hne
        obtain ⟨hm0S, hm0acc_fs⟩ := Finset.mem_sdiff.mp hm0_diff
        have hm0acc : m0 ∉ acc := fun h => hm0acc_fs (List.mem_toFinset.mpr h)
        have hm0_ge : minExtra ≤ m0 := hmin rfl m0 hm0S hm0acc
        have hm0_le : m0 ≤ 30 := (hS_range m0 hm0S).2
        have hd_lt : m0 - minExtra < 31 - minExtra := by omega
        have hall := List.all_eq_true.mp hok.2 (m0 - minExtra) (List.mem_range.mpr hd_lt)
        have hm0_eq : minExtra + (m0 - minExtra) = m0 := by omega
        rw [hm0_eq] at hall
        have helem : acc.elem m0 = false := elem_eq_false_of_not_mem hm0acc
        have hban_false : banned.any (fun t => decide (m0 ≤ t.1) && covers m0 (t.2.1, t.2.2)) = false := by
          rw [List.any_eq_false]
          intro t ht
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          intro hle hcovt
          have hlt := hban m0 hm0S hm0acc t ht hcovt
          omega
        rw [helem, hban_false] at hall
        simp only [Bool.or_self, Bool.false_eq_true, ite_false] at hall
        have hcard' : (S \ (m0 :: acc).toFinset).card ≤ k := by
          have hsdiff : S \ (m0 :: acc).toFinset = (S \ acc.toFinset).erase m0 := by
            ext x; simp [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset]; tauto
          rw [hsdiff, Finset.card_erase_of_mem hm0_diff]
          omega
        refine ih [] banned (m0 + 1) (m0 :: acc) ?_ ?_ hcard' ?_ ?_ ?_ ?_ hall
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hm0S
          · exact hacc_sub m hm
        · exact List.nodup_cons.mpr ⟨hm0acc, hacc_nd⟩
        · simp
        · simp
        · intro m hmS hmnot t ht hcovt
          exact hban m hmS (fun h => hmnot (List.mem_cons_of_mem m0 h)) t ht hcovt
        · intro _ m hmS hmnot
          have hne_m0 : m ≠ m0 := fun h => hmnot (h ▸ List.mem_cons_self)
          have hnot_acc : m ∉ acc := fun h => hmnot (List.mem_cons_of_mem m0 h)
          have hmem : m ∈ S \ acc.toFinset := Finset.mem_sdiff.mpr ⟨hmS, fun h => hnot_acc (List.mem_toFinset.mp h)⟩
          have hle := Finset.min'_le _ m hmem
          change m0 ≤ m at hle
          omega
    | cons p ps =>
      simp only [searchCanon] at hok
      obtain ⟨m1, hm1S, hm1c⟩ := hcov p (by simp)
      have hm1_nacc : m1 ∉ acc := by
        intro h
        have := huncov p (by simp) m1 h
        rw [hm1c] at this
        exact absurd this (by decide)
      let TS := S.filter (fun m => m ∉ acc ∧ covers m p = true)
      have hTS_ne : TS.Nonempty := ⟨m1, Finset.mem_filter.mpr ⟨hm1S, hm1_nacc, hm1c⟩⟩
      let m0 := TS.min' hTS_ne
      have hm0_mem := Finset.mem_filter.mp (TS.min'_mem hTS_ne)
      obtain ⟨hm0S, hm0acc, hm0cov⟩ := hm0_mem
      have hm0_range := hS_range m0 hm0S
      have hd_lt : m0 - 1 < 30 := by omega
      have hall := List.all_eq_true.mp hok (m0 - 1) (List.mem_range.mpr hd_lt)
      have hm0_eq : m0 - 1 + 1 = m0 := by omega
      rw [hm0_eq] at hall
      have helem : acc.elem m0 = false := elem_eq_false_of_not_mem hm0acc
      have hncov : (!covers m0 p) = false := by
        change (!covers (TS.min' hTS_ne) p) = false
        rw [hm0cov]; rfl
      have hban_false : banned.any (fun t => decide (m0 ≤ t.1) && covers m0 (t.2.1, t.2.2)) = false := by
        rw [List.any_eq_false]
        intro t ht
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro hle hcovt
        have hlt := hban m0 hm0S hm0acc t ht hcovt
        omega
      rw [helem, hncov, hban_false] at hall
      simp only [Bool.or_self, Bool.false_eq_true, ite_false] at hall
      have hcard' : (S \ (m0 :: acc).toFinset).card ≤ k := by
        have hm0_diff : m0 ∈ S \ acc.toFinset := Finset.mem_sdiff.mpr ⟨hm0S, fun h => hm0acc (List.mem_toFinset.mp h)⟩
        have hsdiff : S \ (m0 :: acc).toFinset = (S \ acc.toFinset).erase m0 := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset]; tauto
        rw [hsdiff, Finset.card_erase_of_mem hm0_diff]
        omega
      refine ih (ps.filter (fun q => !covers m0 q)) ((m0, p.1, p.2) :: banned) 1 (m0 :: acc)
        ?_ ?_ hcard' ?_ ?_ ?_ ?_ hall
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hm0S
        · exact hacc_sub m hm
      · exact List.nodup_cons.mpr ⟨hm0acc, hacc_nd⟩
      · intro q hq
        exact hcov q (List.mem_cons_of_mem p (List.mem_filter.mp hq).1)
      · intro q hq m hm
        have hq' := List.mem_filter.mp hq
        rcases List.mem_cons.mp hm with rfl | hm
        · simpa using hq'.2
        · exact huncov q (List.mem_cons_of_mem p hq'.1) m hm
      · intro m hmS hmnot t ht hcovt
        rcases List.mem_cons.mp ht with rfl | ht
        · have hne_m0 : m ≠ m0 := fun h => hmnot (h ▸ List.mem_cons_self)
          have hnot_acc : m ∉ acc := fun h => hmnot (List.mem_cons_of_mem m0 h)
          have hmTS : m ∈ TS := Finset.mem_filter.mpr ⟨hmS, hnot_acc, hcovt⟩
          have hle := Finset.min'_le TS m hmTS
          change m0 ≤ m at hle
          omega
        · exact hban m hmS (fun h => hmnot (List.mem_cons_of_mem m0 h)) t ht hcovt
      · intro _ m hmS _
        exact (hS_range m hmS).1

lemma rowTable_differs2_iff (r : Nat) (hr : 1 ≤ r ∧ r ≤ 30) (i1 i2 : Fin 48) :
    differs2 i1 i2 (rowTable.getD r 0) ↔
      covers r ((pairsTF.getD i1.val (0, 0)).1 / 5, (pairsTF.getD i2.val (0, 0)).2 / 5) = true := by
  have hr32 : r < 32 := by omega
  rw [rowTable_getD r hr32]
  have h1 := (List.all_eq_true.mp pairsTF_sound) _ (pairsTF_getD_mem i1.val i1.isLt)
  have h2 := (List.all_eq_true.mp pairsTF_sound) _ (pairsTF_getD_mem i2.val i2.isLt)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  have hlt1 := h1.1.1.1
  have hlt2 := h2.1.1.2
  unfold differs2 covers
  rw [packList_getLsbD _ (48 + i1.val) (by omega), packList_getLsbD _ i2.val (by omega)]
  have hnot : ¬ (48 + i1.val < 48) := by omega
  have hsub : 48 + i1.val - 48 = i1.val := by omega
  simp only [hnot, ite_false, hsub, i2.isLt, ite_true]
  rw [row25_testBit ⟨r, hr32⟩ ⟨_, hlt1⟩, row25_testBit ⟨r, hr32⟩ ⟨_, hlt2⟩]
  simp

lemma colTable_differs2_iff (c : Nat) (hc : 1 ≤ c ∧ c ≤ 30) (i1 i2 : Fin 48) :
    differs2 i1 i2 (colTable.getD c 0) ↔
      covers c ((pairsTF.getD i1.val (0, 0)).1 % 5, (pairsTF.getD i2.val (0, 0)).2 % 5) = true := by
  have hc32 : c < 32 := by omega
  rw [colTable_getD c hc32]
  have h1 := (List.all_eq_true.mp pairsTF_sound) _ (pairsTF_getD_mem i1.val i1.isLt)
  have h2 := (List.all_eq_true.mp pairsTF_sound) _ (pairsTF_getD_mem i2.val i2.isLt)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  have hlt1 := h1.1.1.1
  have hlt2 := h2.1.1.2
  unfold differs2 covers
  rw [packList_getLsbD _ (48 + i1.val) (by omega), packList_getLsbD _ i2.val (by omega)]
  have hnot : ¬ (48 + i1.val < 48) := by omega
  have hsub : 48 + i1.val - 48 = i1.val := by omega
  simp only [hnot, ite_false, hsub, i2.isLt, ite_true]
  rw [col25_testBit ⟨c, hc32⟩ ⟨_, hlt1⟩, col25_testBit ⟨c, hc32⟩ ⟨_, hlt2⟩]
  simp

lemma mem_nonTrivW_iff (w : W) :
    w ∈ nonTrivW ↔ (∃ r ∈ Finset.Icc 1 30, rowTable.getD r 0 = w) ∨
                   (∃ c ∈ Finset.Icc 1 30, colTable.getD c 0 = w) := by
  simp only [nonTrivW, nonTrivList, List.mem_toFinset, List.mem_append, List.mem_map, List.mem_range,
    Finset.mem_Icc]
  constructor
  · rintro (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
    · exact Or.inl ⟨d + 1, by omega, rfl⟩
    · exact Or.inr ⟨d + 1, by omega, rfl⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨c, hc, rfl⟩)
    · left; refine ⟨r - 1, by omega, ?_⟩; congr 1; omega
    · right; refine ⟨c - 1, by omega, ?_⟩; congr 1; omega

lemma nonTriv_inj_row {r1 r2 : Nat} (h1 : r1 ∈ Finset.Icc 1 30) (h2 : r2 ∈ Finset.Icc 1 30)
    (heq : rowTable.getD r1 0 = rowTable.getD r2 0) : r1 = r2 := by
  have hr1 := Finset.mem_Icc.mp h1
  have hr2 := Finset.mem_Icc.mp h2
  have heq' : rowTable.getD ((r1 - 1) + 1) 0 = rowTable.getD ((r2 - 1) + 1) 0 := by
    have e1 : r1 - 1 + 1 = r1 := by omega
    have e2 : r2 - 1 + 1 = r2 := by omega
    rwa [e1, e2]
  have hfin := Fin.val_eq_of_eq (row_inj ⟨r1 - 1, by omega⟩ ⟨r2 - 1, by omega⟩ heq')
  simp at hfin
  omega

lemma nonTriv_inj_col {c1 c2 : Nat} (h1 : c1 ∈ Finset.Icc 1 30) (h2 : c2 ∈ Finset.Icc 1 30)
    (heq : colTable.getD c1 0 = colTable.getD c2 0) : c1 = c2 := by
  have hc1 := Finset.mem_Icc.mp h1
  have hc2 := Finset.mem_Icc.mp h2
  have heq' : colTable.getD ((c1 - 1) + 1) 0 = colTable.getD ((c2 - 1) + 1) 0 := by
    have e1 : c1 - 1 + 1 = c1 := by omega
    have e2 : c2 - 1 + 1 = c2 := by omega
    rwa [e1, e2]
  have hfin := Fin.val_eq_of_eq (col_inj ⟨c1 - 1, by omega⟩ ⟨c2 - 1, by omega⟩ heq')
  simp at hfin
  omega

lemma nonTriv_disjoint {r c : Nat} (hr : r ∈ Finset.Icc 1 30) (hc : c ∈ Finset.Icc 1 30) :
    rowTable.getD r 0 ≠ colTable.getD c 0 := by
  have hr' := Finset.mem_Icc.mp hr
  have hc' := Finset.mem_Icc.mp hc
  have e1 : r - 1 + 1 = r := by omega
  have e2 : c - 1 + 1 = c := by omega
  have h := row_col_disj ⟨r - 1, by omega⟩ ⟨c - 1, by omega⟩
  simpa [e1, e2] using h

lemma find_true_idx (k : Nat) (hk : k < 25) (ht : T_num.testBit k = true) :
    ∃ i : Fin 48, (pairsTF.getD i.val (0, 0)).1 = k := by
  have ha := List.all_eq_true.mp allTrueCovered k (List.mem_range.mpr hk)
  simp only [ht, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at ha
  obtain ⟨p, hp, hpk⟩ := ha
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hp
  have hi48 : i < 48 := pairsTF_len ▸ hi
  refine ⟨⟨i, hi48⟩, ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget, hpk]

lemma find_false_idx (k : Nat) (hk : k < 25) (hf : T_num.testBit k = false) :
    ∃ i : Fin 48, (pairsTF.getD i.val (0, 0)).2 = k := by
  have ha := List.all_eq_true.mp allFalseCovered k (List.mem_range.mpr hk)
  simp only [hf, Bool.false_or, List.any_eq_true, beq_iff_eq] at ha
  obtain ⟨p, hp, hpk⟩ := ha
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hp
  have hi48 : i < 48 := pairsTF_len ▸ hi
  refine ⟨⟨i, hi48⟩, ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget, hpk]

lemma covers_self_false (m i : Nat) : covers m (i, i) = false := by
  simp [covers]

theorem refute (gs : List (Set U × Set U × Bool)) (hlen : gs.length ≤ 6)
    (hmem : T_set ∈ gs.foldl setStep setBase) : False := by
  let gsW := gs.map (fun g => (pack g.1, pack g.2.1, g.2.2))
  have hT_W : goal ∈ gsW.foldl stepW freeW := by
    rw [← pack_T]
    apply pack_foldl gs setBase freeW _ T_set hmem
    rintro X (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [pack_row]; exact rowTable_mem_free _ (mask5_lt a)
    · rw [pack_col]; exact colTable_mem_free _ (mask5_lt a)
  have hrep : represents nonTrivW freeW := fun u hu => hu
  have hbuild : build 6 nonTrivW := by
    have hb := foldl_build gsW freeW nonTrivW hrep hT_W
    have hlenW : gsW.length ≤ 6 := by simpa [gsW] using hlen
    clear hT_W hmem
    have ext_b : ∀ {m n : Nat}, m ≤ n → build m nonTrivW → build n nonTrivW := by
      intro m n hle h
      induction hle with
      | refl => exact h
      | step _ ih => exact Or.inl ih
    exact ext_b hlenW hb
  obtain ⟨L, hLsub, hlive⟩ := compress hbuild
  have hLcard : L.card ≤ 7 := live_card hlive
  let R_nat : Finset Nat := (Finset.Icc 1 30).filter (fun r => rowTable.getD r 0 ∈ L)
  let C_nat : Finset Nat := (Finset.Icc 1 30).filter (fun c => colTable.getD c 0 ∈ L)
  let LR : Finset W := R_nat.image (fun r => rowTable.getD r 0)
  let LC : Finset W := C_nat.image (fun c => colTable.getD c 0)
  have hL_eq : L = LR ∪ LC := by
    ext w
    simp only [Finset.mem_union, Finset.mem_image, LR, LC, R_nat, C_nat, Finset.mem_filter]
    constructor
    · intro hw
      rcases (mem_nonTrivW_iff w).mp (hLsub hw) with ⟨r, hr, rfl⟩ | ⟨c, hc, rfl⟩
      · exact Or.inl ⟨r, ⟨hr, hw⟩, rfl⟩
      · exact Or.inr ⟨c, ⟨hc, hw⟩, rfl⟩
    · rintro (⟨r, ⟨_, hw⟩, rfl⟩ | ⟨c, ⟨_, hw⟩, rfl⟩) <;> exact hw
  have hLR_card : LR.card = R_nat.card := by
    apply Finset.card_image_of_injOn
    intro r1 hr1 r2 hr2 heq
    exact nonTriv_inj_row (Finset.mem_filter.mp hr1).1 (Finset.mem_filter.mp hr2).1 heq
  have hLC_card : LC.card = C_nat.card := by
    apply Finset.card_image_of_injOn
    intro c1 hc1 c2 hc2 heq
    exact nonTriv_inj_col (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 heq
  have hdisj : Disjoint LR LC := by
    rw [Finset.disjoint_left]
    intro w hwR hwC
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hwR
    obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hwC
    exact nonTriv_disjoint (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hc).1 heq.symm
  have hRC_sum : R_nat.card + C_nat.card ≤ 7 := by
    rw [← hLR_card, ← hLC_card, ← Finset.card_union_of_disjoint hdisj, ← hL_eq]
    exact hLcard
  have hsep_cell : ∀ i1 j1 i2 j2 : Nat, i1 < 5 → j1 < 5 → i2 < 5 → j2 < 5 →
      bitAt T_num i1 j1 = true → bitAt T_num i2 j2 = false →
      (∃ r ∈ R_nat, covers r (i1, i2) = true) ∨ (∃ c ∈ C_nat, covers c (j1, j2) = true) := by
    intro i1 j1 i2 j2 hi1 hj1 hi2 hj2 ht hf
    have hk1 : 5 * i1 + j1 < 25 := by omega
    have hk2 : 5 * i2 + j2 < 25 := by omega
    obtain ⟨idx1, hidx1⟩ := find_true_idx (5 * i1 + j1) hk1 ht
    obtain ⟨idx2, hidx2⟩ := find_false_idx (5 * i2 + j2) hk2 hf
    obtain ⟨w, hwL, hdw⟩ := live_separates (differs2 idx1 idx2) (goal_differs2 idx1 idx2)
      (ops_differs2 idx1 idx2) hlive
    have hi1_div : (pairsTF.getD idx1.val (0, 0)).1 / 5 = i1 := by rw [hidx1]; omega
    have hj1_mod : (pairsTF.getD idx1.val (0, 0)).1 % 5 = j1 := by rw [hidx1]; omega
    have hi2_div : (pairsTF.getD idx2.val (0, 0)).2 / 5 = i2 := by rw [hidx2]; omega
    have hj2_mod : (pairsTF.getD idx2.val (0, 0)).2 % 5 = j2 := by rw [hidx2]; omega
    rcases (mem_nonTrivW_iff w).mp (hLsub hwL) with ⟨r, hr, rfl⟩ | ⟨c, hc, rfl⟩
    · left
      refine ⟨r, Finset.mem_filter.mpr ⟨hr, hwL⟩, ?_⟩
      have hdiff := (rowTable_differs2_iff r (Finset.mem_Icc.mp hr) idx1 idx2).mp hdw
      rwa [hi1_div, hi2_div] at hdiff
    · right
      refine ⟨c, Finset.mem_filter.mpr ⟨hc, hwL⟩, ?_⟩
      have hdiff := (colTable_differs2_iff c (Finset.mem_Icc.mp hc) idx1 idx2).mp hdw
      rwa [hj1_mod, hj2_mod] at hdiff
  have hbuild_ws : ∀ (rs cs : List Nat), rs.Nodup → cs.Nodup →
      rs.toFinset = R_nat → cs.toFinset = C_nat →
      checkBase rs cs rowTable colTable = false := by
    intro rs cs hrs_nd hcs_nd hrs_eq hcs_eq
    let rws := rs.map (fun r => rowTable.getD r 0)
    let cws := cs.map (fun c => colTable.getD c 0)
    let ws := rws ++ cws
    have hr_sub : ∀ r ∈ rs, r ∈ Finset.Icc 1 30 := fun r hr =>
      (Finset.mem_filter.mp (hrs_eq ▸ (List.mem_toFinset.mpr hr))).1
    have hc_sub : ∀ c ∈ cs, c ∈ Finset.Icc 1 30 := fun c hc =>
      (Finset.mem_filter.mp (hcs_eq ▸ (List.mem_toFinset.mpr hc))).1
    have hrws_nd : rws.Nodup := by
      apply List.Nodup.map_on _ hrs_nd
      intro r1 hr1 r2 hr2 heq
      exact nonTriv_inj_row (hr_sub r1 hr1) (hr_sub r2 hr2) heq
    have hcws_nd : cws.Nodup := by
      apply List.Nodup.map_on _ hcs_nd
      intro c1 hc1 c2 hc2 heq
      exact nonTriv_inj_col (hc_sub c1 hc1) (hc_sub c2 hc2) heq
    have hws_nd : ws.Nodup := by
      rw [List.nodup_append]
      refine ⟨hrws_nd, hcws_nd, ?_⟩
      rintro w hw1 w' hw2 rfl
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw1
      obtain ⟨c, hc, heq⟩ := List.mem_map.mp hw2
      exact nonTriv_disjoint (hr_sub r hr) (hc_sub c hc) heq.symm
    have hws_eq : ws.toFinset = L := by
      rw [hL_eq]
      ext w
      simp only [ws, rws, cws, LR, LC, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro (⟨r, hr, rfl⟩ | ⟨c, hc, rfl⟩)
        · exact Or.inl ⟨r, hrs_eq ▸ List.mem_toFinset.mpr hr, rfl⟩
        · exact Or.inr ⟨c, hcs_eq ▸ List.mem_toFinset.mpr hc, rfl⟩
      · rintro (⟨r, hr, rfl⟩ | ⟨c, hc, rfl⟩)
        · exact Or.inl ⟨r, List.mem_toFinset.mp (hrs_eq.symm ▸ hr), rfl⟩
        · exact Or.inr ⟨c, List.mem_toFinset.mp (hcs_eq.symm ▸ hc), rfl⟩
    have hws_len : ws.length ≤ 7 := by
      rw [← List.toFinset_card_of_nodup hws_nd, hws_eq]
      exact hLcard
    have hpair_len : (pairSW ws).length = ws.length := by simp [pairSW]
    have hlive_ws : live 6 ws.toFinset := hws_eq ▸ hlive
    unfold checkBase
    change (if (pairSW ws).length == 7 then !opt0 6 (pairSW ws)
            else !optimized 6 (7 - (pairSW ws).length) (pairSW ws)) = false
    rw [hpair_len]
    by_cases h7 : ws.length = 7
    · simp only [h7, beq_self_eq_true, ite_true, Bool.not_eq_false']
      exact opt0_complete 6 ws hws_nd h7 hlive_ws
    · have hne : (ws.length == 7) = false := beq_false_of_ne h7
      simp only [hne, Bool.false_eq_true, ite_false, Bool.not_eq_false']
      exact optimized_complete 6 ws (7 - ws.length) hws_nd (by omega) hlive_ws
  have hchk := checkAll_true
  simp only [checkAll, Bool.and_eq_true] at hchk
  rcases (by omega : R_nat.card ≤ 3 ∨ C_nat.card ≤ 3) with hR3 | hC3
  · have hR_cov : ∀ p ∈ rowPairs, ∃ r ∈ R_nat, covers r p = true := by
      intro ⟨i1, i2⟩ hp
      simp only [rowPairs, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right,
        List.mem_singleton, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hp
      obtain ⟨i1', hi1, i2', hi2, ⟨j, hj, ht, hf⟩, heq⟩ := hp
      injection heq with e1 e2; subst e1; subst e2
      rcases hsep_cell i1 j i2 j hi1 hj hi2 hj ht hf with hr | ⟨c, _, hc⟩
      · exact hr
      · rw [covers_self_false] at hc; exact absurd hc (by decide)
    obtain ⟨rs, hrs_nd, hrs_eq, hrs_ok⟩ := searchCanon_sound 3 rowPairs [] 1 [] _
      R_nat (fun r hr => Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1)
      (by simp) List.nodup_nil (by simpa using hR3) hR_cov (by simp) (by simp)
      (fun _ m hm _ => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) hchk.1
    have hC_cov : ∀ p ∈ allUncoveredCol rs, ∃ c ∈ C_nat, covers c p = true := by
      intro ⟨j1, j2⟩ hp
      simp only [allUncoveredCol, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right,
        List.mem_singleton, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false] at hp
      obtain ⟨j1', hj1, j2', hj2, ⟨i1, hi1, i2, hi2, ⟨ht, hf⟩, hno⟩, heq⟩ := hp
      injection heq with e1 e2; subst e1; subst e2
      rcases hsep_cell i1 j1 i2 j2 hi1 hj1 hi2 hj2 ht hf with ⟨r, hr, hrc⟩ | hc
      · have hr_mem : r ∈ rs := List.mem_toFinset.mp (hrs_eq.symm ▸ hr)
        have hfalse := hno r hr_mem
        simp only [covers, Bool.and_eq_true, Bool.not_eq_true'] at hrc
        exact absurd hrc hfalse
      · exact hc
    have hC_card : C_nat.card ≤ 7 - rs.length := by
      rw [← List.toFinset_card_of_nodup hrs_nd, hrs_eq]
      omega
    obtain ⟨cs, hcs_nd, hcs_eq, hcs_ok⟩ := searchCanon_sound (7 - rs.length) (allUncoveredCol rs) [] 1 [] _
      C_nat (fun c hc => Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1)
      (by simp) List.nodup_nil (by simpa using hC_card) hC_cov (by simp) (by simp)
      (fun _ m hm _ => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) hrs_ok
    have hfalse := hbuild_ws rs cs hrs_nd hcs_nd hrs_eq hcs_eq
    rw [hcs_ok] at hfalse
    exact absurd hfalse (by decide)
  · have hC_cov : ∀ p ∈ colPairs, ∃ c ∈ C_nat, covers c p = true := by
      intro ⟨j1, j2⟩ hp
      simp only [colPairs, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right,
        List.mem_singleton, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hp
      obtain ⟨j1', hj1, j2', hj2, ⟨i, hi, ht, hf⟩, heq⟩ := hp
      injection heq with e1 e2; subst e1; subst e2
      rcases hsep_cell i j1 i j2 hi hj1 hi hj2 ht hf with ⟨r, _, hr⟩ | hc
      · rw [covers_self_false] at hr; exact absurd hr (by decide)
      · exact hc
    obtain ⟨cs, hcs_nd, hcs_eq, hcs_ok⟩ := searchCanon_sound 3 colPairs [] 1 [] _
      C_nat (fun c hc => Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1)
      (by simp) List.nodup_nil (by simpa using hC3) hC_cov (by simp) (by simp)
      (fun _ m hm _ => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) hchk.2
    have hR_cov : ∀ p ∈ allUncoveredRow cs, ∃ r ∈ R_nat, covers r p = true := by
      intro ⟨i1, i2⟩ hp
      simp only [allUncoveredRow, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right,
        List.mem_singleton, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false] at hp
      obtain ⟨i1', hi1, i2', hi2, ⟨j1, hj1, j2, hj2, ⟨ht, hf⟩, hno⟩, heq⟩ := hp
      injection heq with e1 e2; subst e1; subst e2
      rcases hsep_cell i1 j1 i2 j2 hi1 hj1 hi2 hj2 ht hf with hr | ⟨c, hc, hcc⟩
      · exact hr
      · have hc_mem : c ∈ cs := List.mem_toFinset.mp (hcs_eq.symm ▸ hc)
        have hfalse := hno c hc_mem
        simp only [covers, Bool.and_eq_true, Bool.not_eq_true'] at hcc
        exact absurd hcc hfalse
    have hR_card : R_nat.card ≤ 7 - cs.length := by
      rw [← List.toFinset_card_of_nodup hcs_nd, hcs_eq]
      omega
    obtain ⟨rs, hrs_nd, hrs_eq, hrs_ok⟩ := searchCanon_sound (7 - cs.length) (allUncoveredRow cs) [] 1 [] _
      R_nat (fun r hr => Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1)
      (by simp) List.nodup_nil (by simpa using hR_card) hR_cov (by simp) (by simp)
      (fun _ m hm _ => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) hcs_ok
    have hfalse := hbuild_ws rs cs hrs_nd hcs_nd hrs_eq hcs_eq
    rw [hrs_ok] at hfalse
    exact absurd hfalse (by decide)

end PEqualNP.Outside.L_meta_61259

theorem PEqualNP.Outside.L_meta_61259 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 24550465 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, hlen, hm⟩
  exact PEqualNP.Outside.L_meta_61259.refute gs hlen hm
