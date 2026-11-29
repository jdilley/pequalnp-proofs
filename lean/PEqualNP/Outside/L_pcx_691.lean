import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_691

private lemma select_groups {A : Type*} [Fintype A] (f : A → ℕ) {b t : ℕ}
    (hf : ∀ a, f a ≤ b) (ht : t ≤ ∑ a, f a) :
    ∃ s : Finset A, t ≤ ∑ a ∈ s, f a ∧ (∑ a ∈ s, f a) ≤ t+b := by
  classical
  have aux (u : Finset A) (hu : t ≤ ∑ a ∈ u, f a) :
      ∃ s : Finset A, s ⊆ u ∧ t ≤ ∑ a ∈ s, f a ∧ (∑ a ∈ s, f a) ≤ t+b := by
    induction u using Finset.induction_on with
    | empty => exact ⟨∅, by simp, hu, by simp⟩
    | @insert a u ha ih =>
      by_cases h : t ≤ ∑ x ∈ u, f x
      · obtain ⟨s,hs,h₁,h₂⟩ := ih h
        exact ⟨s, hs.trans (Finset.subset_insert _ _), h₁, h₂⟩
      · refine ⟨_, Finset.Subset.rfl, hu, ?_⟩
        rw [Finset.sum_insert ha]
        have := hf a
        omega
  obtain ⟨s,_,h₁,h₂⟩ := aux Finset.univ ht
  exact ⟨s,h₁,h₂⟩

private abbrev Node (m : ℕ) := Fin (m+1)

private def trail {m} (p : Node m → Node m) (hp : ∀ j, j ≠ 0 → p j < j)
    (j : Node m) : Finset (Node m) :=
  if _h : j = 0 then {j} else insert j (trail p hp (p j))
termination_by j.val
decreasing_by exact hp j _h

private lemma trail_self {m p hp} (j : Node m) : j ∈ trail p hp j := by
  rw [trail]
  split <;> simp

private lemma trail_root {m p hp} (j : Node m) : 0 ∈ trail p hp j := by
  rw [trail]
  split
  · rename_i h
    simp [h]
  · exact Finset.mem_insert_of_mem (trail_root (p := p) (hp := hp) (p j))
termination_by j.val
decreasing_by apply hp; assumption

private def branch {m} (p : Node m → Node m) (hp : ∀ j, j ≠ 0 → p j < j)
    (k j : Node m) : Option (Node m) :=
  if j = k then some k else if _h : j = 0 then none else
    if p j = k then some j else branch p hp k (p j)
termination_by j.val
decreasing_by exact hp j _h

private lemma branch_none {m p hp} (k j : Node m) :
    branch p hp k j = none → k ∉ trail p hp j := by
  rw [branch, trail]
  by_cases e : j = k
  · simp [e]
  by_cases z : j = 0
  · simp [z, Ne.symm (z ▸ e)]
  by_cases par : p j = k
  · simp [e,z,par]
  rw [ite_eq_right e, dite_eq_right z, ite_eq_right par, dite_eq_right z, Finset.mem_insert, not_or]
  exact fun h => ⟨Ne.symm e, branch_none k (p j) h⟩
termination_by j.val
decreasing_by exact hp j z

private lemma branch_some {m p hp} (k j t : Node m) (h : branch p hp k j = some t) :
    (j = k ∧ t = k) ∨ (k < t ∧ t ∈ trail p hp j) := by
  rw [branch] at h
  by_cases e : j = k
  · simp [e] at h
    exact Or.inl ⟨e,h.symm⟩
  by_cases z : j = 0
  · rw [ite_eq_right e, dite_eq_left z] at h
    contradiction
  by_cases par : p j = k
  · simp [e,z,par] at h
    subst t
    exact Or.inr ⟨par ▸ hp j z, trail_self j⟩
  rw [ite_eq_right e, dite_eq_right z, ite_eq_right par] at h
  rcases branch_some k (p j) t h with ⟨hx,_⟩ | ⟨hlt,hm⟩
  · exact (par hx).elim
  · exact Or.inr ⟨hlt, by rw [trail, dite_eq_right z]; exact Finset.mem_insert_of_mem hm⟩
termination_by j.val
decreasing_by exact hp j z

private lemma balanced {m N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Node m → Node m) (bag : Node m → Finset V)
    (hp : ∀ j, j ≠ 0 → p j < j)
    (introBag : ∀ v, ∃! j, v ∈ bag j ∧ (j = 0 ∨ v ∉ bag (p j)))
    (pin : Fin N → V) (hpin : Function.Injective pin) (hN : 4 ≤ N) :
    ∃ (k : Node m) (side : V → Bool),
      (∀ j v u, v ∈ bag j → u ∈ bag j → v ∉ bag k → u ∉ bag k → side v = side u) ∧
      N/4 ≤ (Finset.univ.filter (fun i => side (pin i) = true)).card ∧
      N/4 ≤ (Finset.univ.filter (fun i => side (pin i) = false)).card := by
  classical
  let home (v : V) := (introBag v).exists.choose
  have homeSpec (v) : v ∈ bag (home v) ∧ (home v = 0 ∨ v ∉ bag (p (home v))) :=
    (introBag v).exists.choose_spec
  have homeEq (v j) (hv : v ∈ bag j) (hj : j = 0 ∨ v ∉ bag (p j)) : home v = j :=
    (introBag v).unique (homeSpec v) ⟨hv,hj⟩
  let mass (k : Node m) := (Finset.univ.filter (fun i => k ∈ trail p hp (home (pin i)))).card
  let heavy := Finset.univ.filter (fun k => N ≤ 2*mass k)
  have hz : (0 : Node m) ∈ heavy := by
    have h0 : mass 0 = N := by simp [mass, trail_root]
    simp [heavy,h0]
    omega
  let k := heavy.max' ⟨0,hz⟩
  have hk : N ≤ 2*mass k := (Finset.mem_filter.mp (heavy.max'_mem _)).2
  have small (t : Node m) (ht : k < t) : 2*mass t < N := by
    by_contra! h
    exact (not_lt_of_ge (heavy.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) ht
  let tag (v : V) : Option (Node m) ⊕ V :=
    if home v = k then Sum.inr v else Sum.inl (branch p hp k (home v))
  have loc (j : Node m) (v : V) (hv : v ∈ bag j) (hk' : v ∉ bag k) :
      tag v = Sum.inl (branch p hp k j) := by
    let rec walk (i : Node m) (hi : v ∈ bag i) : branch p hp k (home v) = branch p hp k i := by
      by_cases he : home v = i
      · rw [he]
      have h₀ : i ≠ 0 := fun e => he (homeEq v i hi (Or.inl e))
      have hpar : v ∈ bag (p i) := by
        by_contra e
        exact he (homeEq v i hi (Or.inr e))
      have h₁ : i ≠ k := fun e => hk' (e ▸ hi)
      have h₂ : p i ≠ k := fun e => hk' (e ▸ hpar)
      conv_rhs => rw [branch, ite_eq_right h₁, dite_eq_right h₀, ite_eq_right h₂]
      exact walk (p i) hpar
    termination_by i.val
    decreasing_by exact hp i h₀
    have hn : home v ≠ k := fun e => hk' (e ▸ (homeSpec v).1)
    simp [tag,hn,walk j hv]
  let f (g : Option (Node m) ⊕ V) := (Finset.univ.filter (fun i => tag (pin i) = g)).card
  have fbound (g) : f g ≤ (N+1)/2 := by
    cases g with
    | inr v =>
      have : f (.inr v) ≤ 1 := by
        apply Finset.card_le_one_iff.mpr
        intro i j hi hj
        apply hpin
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        simp only [tag] at hi' hj'
        split at hi' <;> split at hj' <;> simp_all
      omega
    | inl o =>
      cases o with
      | none =>
        have hs : Finset.univ.filter (fun i => tag (pin i) = Sum.inl none) ⊆
            Finset.univ.filter (fun i => k ∉ trail p hp (home (pin i))) := by
          intro i hi
          have hi' := (Finset.mem_filter.mp hi).2
          simp only [tag] at hi'
          split at hi' <;> simp_all [branch_none k (home (pin i))]
        have hadd := Finset.card_filter_add_card_filter_not (fun i => k ∈ trail p hp (home (pin i))) (s := Finset.univ)
        have hle := Finset.card_le_card hs
        change f (.inl none) ≤ _ at hle
        change mass k + _ = _ at hadd
        simp only [Finset.card_univ,Fintype.card_fin] at hadd
        omega
      | some t =>
        by_cases ht : k < t
        · have hs : Finset.univ.filter (fun i => tag (pin i) = Sum.inl (some t)) ⊆
              Finset.univ.filter (fun i => t ∈ trail p hp (home (pin i))) := by
            intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            simp only [tag] at hi'
            split at hi' <;> simp_all only [Sum.inl.injEq,reduceCtorEq]
            rcases branch_some _ _ _ hi' with ⟨_,he⟩ | ⟨_,hm⟩
            · exact (ht.ne he.symm).elim
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
          have hm : f (.inl (some t)) ≤ mass t := Finset.card_le_card hs
          have := small t ht
          omega
        · have hem : f (.inl (some t)) = 0 := by
            apply Finset.card_eq_zero.mpr
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            simp only [tag] at hi'
            split at hi' <;> simp_all only [Sum.inl.injEq,reduceCtorEq]
            rcases branch_some _ _ _ hi' with ⟨he,_⟩ | ⟨hlt,_⟩ <;> contradiction
          omega
  have htotal : (∑ g, f g) = N := by
    simpa [f] using Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin N))
      Finset.univ (fun i => tag (pin i))
  obtain ⟨s,hs,ht⟩ := select_groups f fbound (show N/4 ≤ ∑ g, f g by omega)
  let side (v : V) := decide (tag v ∈ s)
  have hc : (∑ g ∈ s, f g) = (Finset.univ.filter (fun i => side (pin i) = true)).card := by
    simpa [f,side] using Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin N)) s
      (fun i => tag (pin i))
  refine ⟨k,side,?_,by omega,?_⟩
  · intro j v u hv hu hvk huk
    simp only [side,loc j v hv hvk,loc j u hu huk]
  · have hadd := Finset.card_filter_add_card_filter_not (fun i => side (pin i) = true) (s := Finset.univ)
    simp only [Bool.not_eq_true,Finset.card_univ,Fintype.card_fin] at hadd
    omega

private lemma min_cross (a b c d : ℕ) (h : a*b ≤ c*d) :
    2 * min a b ≤ c + d := by
  have hm : min a b * min a b ≤ c * d :=
    (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans h
  by_contra! hn
  have hs := Nat.mul_lt_mul_of_lt_of_le hn (show c+d+1 ≤ 2*min a b by omega)
    (by omega : 0 < 2*min a b)
  nlinarith [sq_nonneg ((c : ℤ) - d), sq_nonneg ((d : ℤ) - c)]

private lemma small_histogram {I S : Type*} [Fintype I] [Fintype S]
    (p : I → S → ℕ) (K : ℕ) (hinj : Function.Injective p)
    (hs : ∀ i, ∑ s, p i s ≤ K) :
    Fintype.card I ≤ (Fintype.card S + 1)^K := by
  classical
  let hist (i : I) : Multiset (Option S) := ∑ s, Multiset.replicate (p i s) (some s)
  have hcard (i) : (hist i).card = ∑ s, p i s := by simp [hist]
  let pad (i : I) := hist i + Multiset.replicate (K - (hist i).card) none
  have hlen (i) : (pad i).card = K := by
    simp only [pad, Multiset.card_add, Multiset.card_replicate, hcard]
    have := hs i
    omega
  have hread (i s) : (pad i).count (some s) = p i s := by
    simp [pad, hist, Multiset.count_sum', Multiset.count_replicate]
  let enc (i : I) : List.Vector (Option S) K :=
    ⟨(pad i).toList, by simpa using hlen i⟩
  have henc : Function.Injective enc := by
    intro i j he
    apply hinj
    funext s
    have hp := congrArg (fun x : List.Vector (Option S) K => (x.val : Multiset (Option S))) he
    change ((pad i).toList : Multiset (Option S)) = ((pad j).toList : Multiset (Option S)) at hp
    simp only [Multiset.coe_toList] at hp
    rw [← hread i s, ← hread j s, hp]
  simpa [card_vector] using Fintype.card_le_of_injective enc henc

private lemma packing {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    (M : I → I → S → ℕ) {D : ℕ} (hD : 0 < D)
    (diag : ∀ i, 7*D ≤ 4*∑ s, M i i s)
    (upper : ∀ i, (∑ s, M i i s) ≤ 3*D)
    (off : ∀ i j, i ≠ j → 4*(∑ s, M i j s) ≤ 5*D)
    (cross : ∀ i j s, M i i s * M j j s ≤ M i j s * M j i s) :
    Fintype.card I ≤ (Fintype.card S + 1)^(3*D) ∧
    Fintype.card I ≤ (12*Fintype.card S+1)^Fintype.card S := by
  classical
  let r := Fintype.card S
  have hr : 0 < r := Fintype.card_pos
  have overlap (i j) (hne : i ≠ j) : 4 * (∑ s, min (M i i s) (M j j s)) ≤ 5*D := by
    have t := Finset.sum_le_sum (s := (Finset.univ : Finset S))
      (fun s _ => min_cross _ _ _ _ (cross i j s))
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at t
    have := off i j hne
    have := off j i hne.symm
    omega
  have hinj : Function.Injective (fun i => M i i) := by
    intro i j he
    by_contra hne
    have hh := overlap i j hne
    change M i i = M j j at he
    rw [he] at hh
    simp only [min_self] at hh
    have := diag j
    omega
  refine ⟨small_histogram _ _ hinj upper, ?_⟩
  let q := D / (4*r) + 1
  have hq : 0 < q := Nat.succ_pos _
  have err : r * (q-1) ≤ D/4 := by
    have t := Nat.div_mul_le_self D (4*r)
    dsimp [q]
    apply Nat.le_div_iff_mul_le (by decide : 0 < 4) |>.mpr
    nlinarith
  have hscale : D < q*(4*r) := by
    exact (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_succ_self _)
  have hbound (i s) : M i i s / q < 12*r+1 := by
    have one := Finset.single_le_sum (f := M i i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    have h := (one.trans (upper i))
    apply (Nat.div_lt_iff_lt_mul hq).2
    nlinarith
  let enc (i : I) (s : S) : Fin (12*r+1) := ⟨_, hbound i s⟩
  have henc : Function.Injective enc := by
    intro i j he
    by_contra hne
    have hp (s) : M i i s ≤ min (M i i s) (M j j s) + (q-1) := by
      have heq : M i i s / q = M j j s / q := congrArg Fin.val (congrFun he s)
      have h₁ := Nat.mod_add_div (M i i s) q
      have h₂ := Nat.mod_add_div (M j j s) q
      have h₃ := Nat.mod_lt (M i i s) hq
      rw [heq] at h₁
      omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset S)) (fun s _ => hp s)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    change r * (q-1) ≤ D/4 at err
    have h := overlap i j hne
    have hd := diag i
    change (∑ s, M i i s) ≤ (∑ s, min (M i i s) (M j j s)) + r * (q-1) at hsum
    omega
  simpa [r, Fintype.card_fun] using Fintype.card_le_of_injective enc henc

private abbrev Edge (h n : ℕ) := (Fin (h+1) × Fin n) ⊕ (Fin h × Fin (n+1))

private def quiet (H V : ℕ → ℕ → Bool) (r c : ℕ) :=
  ∀ b d : Bool, H (r+b.toNat) c = V r (c+d.toNat)

private lemma same_row {H V : ℕ → ℕ → Bool} {r n : ℕ}
    (rows : ∀ c < n, quiet H V r c) (c : ℕ) (hc : c < n) :
    H r c = H r 0 := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have e := rows (c+1) hc false false
    have e' := rows c (by omega) false true
    simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero] at e e'
    exact e.trans (e'.symm.trans (ih (by omega)))

private lemma same_col {H V : ℕ → ℕ → Bool} {c h : ℕ}
    (cols : ∀ r < h, quiet H V r c) (r : ℕ) (hr : r ≤ h) :
    H r c = H 0 c := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have e := cols r (by omega) true false
    have e' := cols r (by omega) false false
    simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero] at e e'
    exact e.trans (e'.symm.trans (ih (by omega)))

private lemma mixed_cells (H V : ℕ → ℕ → Bool) {h n N : ℕ} (hN : 4*N ≤ n)
    (hn : n ≤ h)
    (bal : ∀ b : Bool, N/4 ≤ (Finset.univ.filter (fun t : Fin N => H (4*t.val) 0 = b)).card) :
    ∃ (S : Finset (Fin N)) (r c : S → ℕ), N/4 ≤ S.card ∧
      (∀ t, r t < h ∧ c t < n ∧ ¬ quiet H V (r t) (c t)) ∧
      ((∀ t, r t = 4*t.val.val) ∨ (∀ t, c t = 4*t.val.val)) := by
  classical
  let bad := Finset.univ.filter (fun t : Fin N => ∃ c < n, ¬ quiet H V (4*t.val) c)
  by_cases hb : N/4 ≤ bad.card
  · have p (t : bad) : ∃ c < n, ¬ quiet H V (4*t.val.val) c := (Finset.mem_filter.mp t.property).2
    refine ⟨bad,fun t => 4*t.val.val,fun t => (p t).choose,hb,?_,Or.inl (fun _ => rfl)⟩
    intro t
    have ht := t.val.isLt
    exact ⟨show 4*t.val.val < h by omega,(p t).choose_spec⟩
  have good (b : Bool) : ∃ t : Fin N, H (4*t.val) 0 = b ∧ ∀ c < n, quiet H V (4*t.val) c := by
    by_contra! hh
    have sub : Finset.univ.filter (fun t : Fin N => H (4*t.val) 0 = b) ⊆ bad := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh t (Finset.mem_filter.mp ht).2⟩
    exact hb ((bal b).trans (Finset.card_le_card sub))
  obtain ⟨u,hu,ru⟩ := good true
  obtain ⟨v,hv,rv⟩ := good false
  have p (t : Fin N) : ∃ r < h, ¬ quiet H V r (4*t.val) := by
    by_contra! hh
    have ht := t.isLt
    have hu' := u.isLt
    have hv' := v.isLt
    have eu := (same_col hh (4*u.val) (by omega)).symm.trans (same_row ru (4*t.val) (by omega))
    have ev := (same_col hh (4*v.val) (by omega)).symm.trans (same_row rv (4*t.val) (by omega))
    rw [hu] at eu
    rw [hv] at ev
    exact Bool.noConfusion (eu.symm.trans ev)
  refine ⟨Finset.univ,fun t => (p t.val).choose,fun t => 4*t.val.val,?_,?_,Or.inr (fun _ => rfl)⟩
  · simp
    omega
  · intro t
    have ht := t.val.isLt
    exact ⟨(p t.val).choose_spec.1, show 4*t.val.val < n by omega, (p t.val).choose_spec.2⟩

private structure Sites (I : Type*) where
  r : I → ℕ
  c : I → ℕ
  b : I → Bool
  d : I → Bool
  sep : ∀ t u, r t ≤ r u + 3 → r u ≤ r t + 3 → c t ≤ c u + 3 → c u ≤ c t + 3 → t = u

private def active {I : Type*} (s : Sites I) (x : I → Bool) (i j : ℕ) :=
  ∃ t, x t = true ∧ s.r t + (s.b t).toNat = i ∧ s.c t + (s.d t).toNat = j

private lemma onebit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

private lemma far {I : Type*} (s : Sites I) (x : I → Bool) {i j k l : ℕ}
    (hi : i ≤ k+1) (hk : k ≤ i+1) (hj : j ≤ l+1) (hl : l ≤ j+1)
    (hne : i ≠ k ∨ j ≠ l) : ¬(active s x i j ∧ active s x k l) := by
  rintro ⟨⟨t,_,h₁,h₂⟩,⟨u,_,h₃,h₄⟩⟩
  have := onebit (s.b t)
  have := onebit (s.b u)
  have := onebit (s.d t)
  have := onebit (s.d u)
  have e := s.sep t u (by omega) (by omega) (by omega) (by omega)
  subst u
  omega

private lemma active_corner {I : Type*} (s : Sites I) (x : I → Bool) (t : I) (a b : Bool) :
    active s x (s.r t+a.toNat) (s.c t+b.toNat) ↔ x t = true ∧ s.b t = a ∧ s.d t = b := by
  constructor
  · rintro ⟨u,hx,hr,hc⟩
    have := onebit a
    have := onebit b
    have := onebit (s.b u)
    have := onebit (s.d u)
    have e := s.sep t u (by omega) (by omega) (by omega) (by omega)
    subst u
    exact ⟨hx,by cases h : s.b t <;> cases a <;> simp_all,by cases h : s.d t <;> cases b <;> simp_all⟩
  · rintro ⟨hx,ha,hb⟩
    exact ⟨t,hx,by rw [ha],by rw [hb]⟩

private def base (i j : ℕ) : ℤ := ((i+j)%2 : ℕ)

open scoped Classical in
private noncomputable def pot {I : Type*} (s : Sites I) (x : I → Bool) (i j : ℕ) : ℤ :=
  if active s x i j then 2-3*base i j else base i j

private lemma unit_step {I : Type*} (s : Sites I) (x : I → Bool) (i j k l : ℕ)
    (step : k = i+1 ∧ l = j ∨ k = i ∧ l = j+1) :
    pot s x k l - pot s x i j = -1 ∨ pot s x k l - pot s x i j = 1 := by
  have h := far s x (i := i) (j := j) (k := k) (l := l) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hbase : base i j + base k l = 1 := by unfold base; omega
  have h₀ : 0 ≤ base i j := by unfold base; omega
  have h₁ : base i j ≤ 1 := by unfold base; omega
  by_cases ha : active s x i j <;> by_cases hb : active s x k l <;>
    simp only [pot,ha,hb,ite_true,ite_false] <;> first | exact (h ⟨ha,hb⟩).elim | omega

private def encStep (z : ℤ) : ZMod 3 := if z = -1 then 0 else 1

private def signStep (z : ZMod 3) : ℤ := if z = 0 then -1 else 1

private lemma readStep {z : ℤ} (hz : z = -1 ∨ z = 1) : signStep (encStep z) = z := by
  rcases hz with rfl | rfl <;> norm_num [signStep,encStep]

private lemma twist (rt ct a b c d : Bool) (f g : Bool → Bool → ℤ)
    (hs : ∀ i j, (i ≠ rt ∨ j ≠ ct) → f i j = g i j)
    (hd : f rt ct ≠ g rt ct)
    (cut : (if rt then b else a) ≠ (if ct then d else c)) :
    (if a then f false true - f false false else g false true - g false false) +
    (if d then f true true - f false true else g true true - g false true) ≠
    (if c then f true false - f false false else g true false - g false false) +
    (if b then f true true - f true false else g true true - g true false) := by
  cases rt <;> cases ct
  all_goals
    simp only [Bool.forall_bool] at hs
    simp at hs cut
    rcases hs with ⟨h₁,h₂⟩
    try obtain ⟨h₁,h₃⟩ := h₁
    try obtain ⟨h₂,h₄⟩ := h₂
    simp only [*]
    split_ifs <;> simp_all <;> omega

private def mix {E T : Type*} (side : E → Bool) (x y : E → T) (v : E) : T :=
  if side v then x v else y v

private lemma mix_restore {E T : Type*} (side : E → Bool) (x y : E → T) :
    mix side (mix side x y) (mix side y x) = x := by
  funext v
  cases h : side v <;> simp [mix,h]

private def proper {V T : Type*} (G : SimpleGraph V) (x : V → T) :=
  ∀ v u, G.Adj v u → x v ≠ x u

private lemma mix_proper {V T : Type*} (G : SimpleGraph V) (side : V → Bool) (B : Finset V)
    (sep : ∀ v u, G.Adj v u → v ∉ B → u ∉ B → side v = side u)
    {x y : V → T} (hx : proper G x) (hy : proper G y) (he : ∀ v ∈ B, x v = y v) :
    proper G (mix side x y) := by
  intro v u huv
  by_cases hv : v ∈ B
  · cases hu : side u <;> cases h : side v <;>
      simp [mix,h,hu] <;>
      first | exact hx v u huv | exact hy v u huv | simpa [he v hv] using hx v u huv | simpa [← he v hv] using hy v u huv
  by_cases hu : u ∈ B
  · cases h : side v <;> cases h' : side u <;>
      simp [mix,h,h'] <;>
      first | exact hx v u huv | exact hy v u huv |
        simpa [he u hu] using hx v u huv | simpa [← he u hu] using hy v u huv
  have hh := sep v u huv hv hu
  cases h : side u <;> simp [mix,hh,h,hx v u huv,hy v u huv]

open scoped Classical in
private lemma color_matrix {E A I : Type*} [Fintype A] (G : SimpleGraph (E ⊕ A))
    (side : E ⊕ A → Bool) (B : Finset (E ⊕ A))
    (sep : ∀ v u, G.Adj v u → v ∉ B → u ∉ B → side v = side u)
    (word : I → E → ZMod 3) :
    let x := fun i j => mix (fun e => side (.inl e)) (word i) (word j)
    ∃ M : I → I → (B → ZMod 3) → ℕ,
      (∀ i j, (∑ c, M i j c) =
        (Finset.univ.filter (fun y : A → ZMod 3 => proper G (Sum.elim (x i j) y))).card) ∧
      ∀ i j c, M i i c * M j j c ≤ M i j c * M j i c := by
  classical
  intro x
  let good (i j : I) := Finset.univ.filter (fun y : A → ZMod 3 => proper G (Sum.elim (x i j) y))
  let bound (i j : I) (y : A → ZMod 3) (b : B) := Sum.elim (x i j) y b.val
  let fiber (i j : I) (c : B → ZMod 3) := (good i j).filter (fun y => bound i j y = c)
  refine ⟨fun i j c => (fiber i j c).card, ?_, ?_⟩
  · intro i j
    simpa [fiber,good] using
      Finset.sum_card_fiberwise_eq_card_filter (good i j) Finset.univ (bound i j)
  · intro i j c
    let sa (a : A) := side (.inr a)
    have glue (i j : I) (y : fiber i i c) (z : fiber j j c) :
        mix sa y.val z.val ∈ fiber i j c := by
      have hy := (Finset.mem_filter.mp y.property)
      have hz := (Finset.mem_filter.mp z.property)
      let l := Sum.elim (x i i) y.val
      let r := Sum.elim (x j j) z.val
      have same (v) (hv : v ∈ B) : l v = r v :=
        (congrFun hy.2 ⟨v,hv⟩).trans (congrFun hz.2 ⟨v,hv⟩).symm
      have mixeq : Sum.elim (x i j) (mix sa y.val z.val) = mix side l r := by
        funext v
        cases v with
        | inl e => cases h : side (.inl e) <;> simp [x,l,r,mix,h]
        | inr a => rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · rw [mixeq]
        exact mix_proper G side B sep (Finset.mem_filter.mp hy.1).2 (Finset.mem_filter.mp hz.1).2 same
      · funext b
        change Sum.elim _ _ b.val = _
        rw [mixeq]
        cases h : side b.val <;> simp [mix,h] <;>
          first | exact congrFun hy.2 b | exact congrFun hz.2 b
    let f (v : fiber i i c × fiber j j c) : fiber i j c × fiber j i c :=
      (⟨_,glue i j v.1 v.2⟩, ⟨_,glue j i v.2 v.1⟩)
    have hf : Function.Injective f := by
      intro v u he
      have h₁ := congrArg (fun z : fiber i j c × fiber j i c => mix sa z.1.val z.2.val) he
      have h₂ := congrArg (fun z : fiber i j c × fiber j i c => mix sa z.2.val z.1.val) he
      apply Prod.ext <;> apply Subtype.ext
      · simpa [f,mix_restore] using h₁
      · simpa [f,mix_restore] using h₂
    simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hf

private def hor {h n} (side : Edge h n → Bool) (i j : ℕ) :=
  if hi : i < h+1 then if hj : j < n then side (.inl (⟨i,hi⟩,⟨j,hj⟩)) else false else false

private def ver {h n} (side : Edge h n → Bool) (i j : ℕ) :=
  if hi : i < h then if hj : j < n+1 then side (.inr (⟨i,hi⟩,⟨j,hj⟩)) else false else false

private def heightOK {h n} (x : Edge h n → ZMod 3) :=
  ∃ H : Fin (h+1) → Fin (n+1) → ℤ,
    (∀ i j, H i j.succ - H i j.castSucc = signStep (x (Sum.inl (i,j)))) ∧
    (∀ i j, H i.succ j - H i.castSucc j = signStep (x (Sum.inr (i,j))))

private noncomputable def grad {h n I} (s : Sites I) (x : I → Bool) : Edge h n → ℤ
  | .inl (i,j) => pot s x i.val (j.val+1) - pot s x i.val j.val
  | .inr (i,j) => pot s x (i.val+1) j.val - pot s x i.val j.val

private noncomputable def pattern {h n I} (s : Sites I) (x : I → Bool) (e : Edge h n) :=
  encStep (grad s x e)

private lemma read_pattern {h n I} (s : Sites I) (x : I → Bool) (e : Edge h n) :
    signStep (pattern s x e) = grad s x e := by
  apply readStep
  cases e with
  | inl ij => exact unit_step s x _ _ _ _ (Or.inr ⟨rfl,rfl⟩)
  | inr ij => exact unit_step s x _ _ _ _ (Or.inl ⟨rfl,rfl⟩)

private lemma match_height {h n I} (s : Sites I) (x : I → Bool) :
    heightOK (h := h) (n := n) (pattern s x) := by
  refine ⟨fun i j => pot s x i.val j.val,?_,?_⟩ <;> intro i j <;> rw [read_pattern] <;> rfl

private lemma curl_zero {h n} {z : Edge h n → ZMod 3} (ok : heightOK z)
    (i : Fin h) (j : Fin n) :
    signStep (z (.inl (i.castSucc,j))) + signStep (z (.inr (i,j.succ))) =
    signStep (z (.inr (i,j.castSucc))) + signStep (z (.inl (i.succ,j))) := by
  obtain ⟨p,h₁,h₂⟩ := ok
  rw [← h₁, ← h₂, ← h₂, ← h₁]
  omega

private lemma mismatch {h n I} (s : Sites I) (side : Edge h n → Bool)
    (hr : ∀ t, s.r t < h) (hc : ∀ t, s.c t < n)
    (cut : ∀ t, hor side (s.r t+(s.b t).toNat) (s.c t) ≠ ver side (s.r t) (s.c t+(s.d t).toNat))
    (x y : I → Bool) (he : x ≠ y) :
    ¬heightOK (mix side (pattern s x) (pattern s y)) := by
  classical
  intro ok
  obtain ⟨t,ht⟩ : ∃ t, x t ≠ y t := Function.ne_iff.mp he
  let i : Fin h := ⟨_,hr t⟩
  let j : Fin n := ⟨_,hc t⟩
  let P (z : I → Bool) (a b : Bool) := pot s z (s.r t+a.toNat) (s.c t+b.toNat)
  have same (a b : Bool) (hab : a ≠ s.b t ∨ b ≠ s.d t) : P x a b = P y a b := by
    unfold P pot
    rw [active_corner,active_corner]
    rcases hab with hh | hh <;> simp [Ne.symm hh]
  have diff : P x (s.b t) (s.d t) ≠ P y (s.b t) (s.d t) := by
    unfold P pot
    rw [active_corner,active_corner]
    cases hx : x t <;> cases hy : y t <;> simp_all <;> omega
  let a := side (.inl (i.castSucc,j))
  let b := side (.inl (i.succ,j))
  let c := side (.inr (i,j.castSucc))
  let d := side (.inr (i,j.succ))
  have cut' : (if s.b t then b else a) ≠ (if s.d t then d else c) := by
    have ht' := cut t
    have hi := hr t
    have hj := hc t
    have hi' : s.r t+1 < h+1 := by omega
    have hj' : s.c t+1 < n+1 := by omega
    cases hb : s.b t <;> cases hd : s.d t <;>
      simpa [a,b,c,d,i,j,hor,ver,hb,hd,hi,hj,hi',hj',Nat.lt_succ_of_lt hi,Nat.lt_succ_of_lt hj] using ht'
  have hbad := twist (s.b t) (s.d t) a b c d (P x) (P y) same diff cut'
  apply hbad
  have ee (e : Edge h n) : signStep (mix side (pattern s x) (pattern s y) e) =
      if side e then grad s x e else grad s y e := by
    cases hh : side e <;> simp [mix,hh,read_pattern]
  simpa [ee,a,b,c,d,P,i,j,grad] using curl_zero ok i j

private lemma choose_sites {h n N : ℕ} (side : Edge h n → Bool) (hN : 4*N ≤ n) (hn : n ≤ h)
    (bal : ∀ b : Bool, N/4 ≤ (Finset.univ.filter (fun t : Fin N => hor side (4*t.val) 0 = b)).card) :
    ∃ (S : Finset (Fin N)) (s : Sites S), N/4 ≤ S.card ∧
      (∀ t, s.r t < h) ∧ (∀ t, s.c t < n) ∧
      (∀ t, hor side (s.r t+(s.b t).toNat) (s.c t) ≠ ver side (s.r t) (s.c t+(s.d t).toNat)) := by
  classical
  obtain ⟨S,r,c,hsize,hcells,hline⟩ := mixed_cells (hor side) (ver side) hN hn bal
  have mixed (t : S) : ∃ b d : Bool, hor side (r t+b.toNat) (c t) ≠ ver side (r t) (c t+d.toNat) := by
    have hh := (hcells t).2.2
    simpa only [quiet,not_forall] using hh
  choose b d hcut using mixed
  refine ⟨S, ⟨r,c,b,d,?_⟩,hsize,fun t => (hcells t).1,fun t => (hcells t).2.1,hcut⟩
  intro t u h₁ h₂ h₃ h₄
  apply Subtype.ext
  apply Fin.ext
  rcases hline with hh | hh
  · rw [hh t,hh u] at h₁ h₂
    omega
  · rw [hh t,hh u] at h₃ h₄
    omega

private lemma estimates {n k r w D : ℕ} (hD : 0 < D) (hr : 0 < r) (hw : r ≤ 3^w)
    (hk : n/4/4 ≤ k) (h₁ : 2^k ≤ (r+1)^(3*D)) (h₂ : 2^k ≤ (12*r+1)^r) :
    1+Nat.log 3 (n+1)+n/D ≤ 128*(w+1) := by
  have hn : n+1 ≤ 16*(k+1) := by omega
  have hbase : r+1 ≤ 2^(2*(w+1)) := by
    rw [pow_mul]
    change r+1 ≤ 4^(w+1)
    rw [pow_succ]
    have h := hw.trans (Nat.pow_le_pow_left (by decide : 3 ≤ 4) w)
    have hpos : 0 < 4^w := by positivity
    omega
  have hk₁ : k ≤ (2*(w+1))*(3*D) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact h₁.trans (Nat.pow_le_pow_left hbase _)
  have hdiv : n/D < 96*(w+1)+16 := by
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    nlinarith
  have hk₂ : k ≤ (12*r+1)*r := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact h₂.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := 12*r+1)).le _)
  have hrw := Nat.mul_le_mul hw hw
  have hpow : n+1 ≤ 3^(5+(w+w)) := by
    rw [pow_add, pow_add]
    norm_num
    nlinarith [Nat.mul_le_mul_left r (show 1 ≤ r by omega)]
  have hlog := Nat.log_mono_right (b := 3) hpow
  rw [Nat.log_pow (by decide)] at hlog
  omega

open scoped Classical in
private lemma finish {h n a m w D : ℕ} (hn : 0 < n) (hhn : n ≤ h)
    (G : SimpleGraph (Edge h n ⊕ Fin a)) (p : Node m → Node m)
    (bag : Node m → Finset (Edge h n ⊕ Fin a))
    (hp : ∀ j, j ≠ 0 → p j < j) (hw : ∀ j, (bag j).card ≤ w)
    (hu : ∀ v, ∃! j, v ∈ bag j ∧ (j = 0 ∨ v ∉ bag (p j)))
    (hadj : ∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) (hD : 0 < D)
    (A : ∀ x : Edge h n → ZMod 3, (∀ e, x e = 0 ∨ x e = 1) →
      let d := if heightOK x then 2*D else D
      let cnt := (Finset.univ.filter (fun y : Fin a → ZMod 3 => proper G (Sum.elim x y))).card
      4*cnt ≤ 4*d+D ∧ 4*d ≤ 4*cnt+D) :
    1+Nat.log 3 (n+1)+n/D ≤ 128*(w+1) := by
  classical
  let N := n/4
  by_cases hN : 4 ≤ N
  swap
  · have hd := Nat.div_le_self n D
    have hl := Nat.log_le_self 3 (n+1)
    dsimp [N] at hN
    omega
  have idx (t : Fin N) : 4*t.val < h+1 := by
    have ht := t.isLt
    dsimp [N] at ht
    omega
  let first (t : Fin N) : Edge h n := .inl (⟨4*t.val,idx t⟩,⟨0,hn⟩)
  let pin (t : Fin N) : Edge h n ⊕ Fin a := .inl (first t)
  have inj : Function.Injective pin := by
    intro u v he
    have h := congrArg (fun z : Edge h n ⊕ Fin a =>
      z.elim (fun e => e.elim (fun ij => ij.1.val) (fun _ => 0)) (fun _ => 0)) he
    change 4*u.val = 4*v.val at h
    exact Fin.ext (by omega)
  obtain ⟨k,side,sep,bal₁,bal₀⟩ := balanced p bag hp hu pin inj hN
  let sideE (e : Edge h n) := side (.inl e)
  have pre (t : Fin N) : hor sideE (4*t.val) 0 = side (pin t) := by
    simp [hor,idx t,hn,pin,first,sideE]
  have bal (b : Bool) : N/4 ≤ (Finset.univ.filter (fun t : Fin N => hor sideE (4*t.val) 0 = b)).card := by
    simp only [pre]
    cases b <;> assumption
  obtain ⟨S,s,hs,hr,hc,cut⟩ := choose_sites sideE (show 4*N ≤ n by dsimp [N]; omega) hhn bal
  let mixword (i j : S → Bool) := mix sideE (pattern s i) (pattern s j)
  have block v u (ha : G.Adj v u) : v ∉ bag k → u ∉ bag k → side v = side u := by
    obtain ⟨t,hv,hu'⟩ := hadj v u ha
    exact sep t v u hv hu'
  obtain ⟨M,sumM,cross⟩ := color_matrix G side (bag k) block (fun i : S → Bool => pattern s i)
  have sum' (i j : S → Bool) : (∑ u, M i j u) = (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
      proper G (Sum.elim (mixword i j) y))).card := by
    convert! sumM i j using 1 <;> congr!
  have bin (i j : S → Bool) (e) : mixword i j e = 0 ∨ mixword i j e = 1 := by
    unfold mixword mix pattern encStep
    split <;> split <;> simp
  have eqmatch (i : S → Bool) : mixword i i = pattern s i := by
    funext e
    cases he : sideE e <;> simp [mixword,mix,he]
  have good (i : S → Bool) : 7*D ≤ 4*∑ u, M i i u ∧ (∑ u, M i i u) ≤ 3*D := by
    have hh := A (mixword i i) (bin i i)
    have ho : heightOK (mixword i i) := (eqmatch i) ▸ match_height s i
    simp only [ho,ite_true] at hh
    rw [sum']
    omega
  have bad (i j : S → Bool) (hne : i ≠ j) : 4*(∑ u, M i j u) ≤ 5*D := by
    have hh := A (mixword i j) (bin i j)
    have ho : ¬heightOK (mixword i j) := mismatch s sideE hr hc cut i j hne
    simp only [ho,ite_false] at hh
    rw [sum']
    omega
  obtain ⟨p₁,p₂⟩ := packing M hD (fun i => (good i).1) (fun i => (good i).2) bad cross
  let R := Fintype.card ((bag k) → ZMod 3)
  have hR : R ≤ 3^w := by
    simpa [R,Fintype.card_fun,ZMod.card] using
      (Nat.pow_le_pow_right (by decide : 0 < 3) (hw k))
  apply estimates hD (r := R) Fintype.card_pos hR hs
  · simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,R] using p₁
  · simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,R] using p₂

end PEqualNP.Outside.L_pcx_691

theorem PEqualNP.Outside.L_pcx_691 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ C : ℕ, 0 < C ∧ ∀ h n : ℕ, 0 < n → n ≤ h →
  let E := (Fin (h+1) × Fin n) ⊕ (Fin h × Fin (n+1))
  let sign := fun z : ZMod 3 => if z = 0 then (-1 : ℤ) else 1
  let heights := fun x : E → ZMod 3 =>
    ∃ H : Fin (h+1) → Fin (n+1) → ℤ,
      (∀ i j, H i j.succ - H i j.castSucc = sign (x (Sum.inl (i,j)))) ∧
      (∀ i j, H i.succ j - H i.castSucc j = sign (x (Sum.inr (i,j))))
  ∀ (a m w D : ℕ) (G : SimpleGraph (E ⊕ Fin a))
      (parent : Fin (m+1) → Fin (m+1)) (bag : Fin (m+1) → Finset (E ⊕ Fin a)),
    (∀ j, j ≠ 0 → parent j < j) → (∀ j, (bag j).card ≤ w) →
    (∀ v, ∃! j, v ∈ bag j ∧ (j = 0 ∨ v ∉ bag (parent j))) →
    (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) → 0 < D →
    let count := fun x : E → ZMod 3 => (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
        ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)).card
    (∀ x, (∀ i, x i = 0 ∨ x i = 1) →
      let d := if heights x then 2*D else D
      4 * count x ≤ 4*d+D ∧ 4*d ≤ 4 * count x + D) →
    1+Nat.log 3 (n+1)+n/D ≤ C*(w+1)) := by
  classical
  refine ⟨128, by decide, ?_⟩
  intro h n hn hhn
  dsimp only
  intro a m w D G p bag hp hw hu hadj hD A
  apply PEqualNP.Outside.L_pcx_691.finish hn hhn G p bag hp hw hu hadj hD
  intro x hx
  dsimp only [PEqualNP.Outside.L_pcx_691.proper, PEqualNP.Outside.L_pcx_691.heightOK,
    PEqualNP.Outside.L_pcx_691.signStep]
  convert! A x hx using 1 <;> congr!
  all_goals
    funext m n
    apply ite_cond_congr
    congr!
