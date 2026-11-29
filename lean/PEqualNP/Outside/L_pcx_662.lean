import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_662

open Finset

private lemma succ_pow_ge (b : ℕ) : ∀ k : ℕ, 1 ≤ k → b ^ k + k * b ^ (k - 1) ≤ (b + 1) ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := succ_pow_ge b (k + 1) (by omega)
    have h1 : b ^ (k + 1) + (k + 1) * b ^ k ≤ (b + 1) ^ (k + 1) := by simpa using ih
    have hmul : (b + 1) * (b ^ (k + 1) + (k + 1) * b ^ k) =
        b ^ (k + 2) + (k + 2) * b ^ (k + 1) + (k + 1) * b ^ k := by ring
    have h2 : b ^ (k + 2) + (k + 2) * b ^ (k + 1) ≤ (b + 1) * (b ^ (k + 1) + (k + 1) * b ^ k) := by
      rw [hmul]
      omega
    calc
      b ^ (k + 2) + (k + 2) * b ^ (k + 1)
          ≤ (b + 1) * (b ^ (k + 1) + (k + 1) * b ^ k) := h2
      _ ≤ (b + 1) * (b + 1) ^ (k + 1) := Nat.mul_le_mul_left (b + 1) h1
      _ = (b + 1) ^ (k + 2) := by ring

private lemma two_mul_pred_pow_le_pow (a : ℕ) (ha : 1 ≤ a) : 2 * (a - 1) ^ a ≤ a ^ a := by
  rcases a with _ | b
  · omega
  · rcases b with _ | c
    · simp
    · have h := succ_pow_ge (c + 1) (c + 2) (by omega)
      have h2 : (c + 1) ^ (c + 2) ≤ (c + 2) * (c + 1) ^ (c + 1) := by
        calc
          (c + 1) ^ (c + 2) = (c + 1) * (c + 1) ^ (c + 1) := by ring
          _ ≤ (c + 2) * (c + 1) ^ (c + 1) := Nat.mul_le_mul_right _ (by omega)
      simpa using le_trans (by omega : 2 * (c + 1) ^ (c + 2) ≤ (c + 1) ^ (c + 2) + (c + 2) * (c + 1) ^ (c + 1)) h

private lemma le_two_pow_self (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    omega

private lemma mul_pred_div_two_add_one_le_pow (m : ℕ) (hm : 1 ≤ m) :
    m * (m - 1) / 2 + 1 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have ihm := ih (by omega)
      have hdiv : (m + 1 + 1) * (m + 1 + 1 - 1) / 2 = (m + 1) * (m + 1 - 1) / 2 + (m + 1) := by
        rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
        rw [show (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) by ring]
        rw [Nat.add_mul_div_left _ _ (by omega)]
      have h2 : m + 1 ≤ 2 ^ (m + 1) := by
        have := le_two_pow_self (m + 1)
        omega
      rw [hdiv, pow_succ']
      omega

private def boundedSeqs (k m : ℕ) : Finset (Fin k → Fin (m + 1)) :=
  Finset.univ.filter (fun f => (∑ i : Fin k, (f i).val) ≤ m)

private lemma boundedSeqs_card_le : ∀ k m : ℕ, (boundedSeqs k m).card ≤ (m + k).choose k
  | 0, m => by
    have h1 : (boundedSeqs 0 m).card ≤ Fintype.card (Fin 0 → Fin (m + 1)) :=
      Finset.card_le_univ _
    simpa using h1
  | k + 1, 0 => by
    have h1 : (boundedSeqs (k + 1) 0).card ≤ Fintype.card (Fin (k + 1) → Fin 1) :=
      Finset.card_le_univ _
    simpa [Fintype.card_fun] using h1
  | k + 1, m + 1 => by
    let S := boundedSeqs (k + 1) (m + 1)
    let A := S.filter (fun f => (f 0).val = 0)
    let B := S.filter (fun f => ¬ (f 0).val = 0)
    have hsplit : A.card + B.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (fun f : Fin (k + 1) → Fin (m + 2) => (f 0).val = 0)
    let tailFn : (Fin (k + 1) → Fin (m + 2)) → (Fin k → Fin (m + 2)) :=
      fun f i => f i.succ
    have hA_inj : Set.InjOn tailFn A := by
      intro f hf g hg hfg
      have hf0 : (f 0).val = 0 := (Finset.mem_filter.mp hf).2
      have hg0 : (g 0).val = 0 := (Finset.mem_filter.mp hg).2
      funext j
      refine Fin.cases ?_ (fun i => congrFun hfg i) j
      exact Fin.ext (by omega)
    have hA_mem : ∀ f ∈ A, tailFn f ∈ boundedSeqs k (m + 1) := by
      intro f hf
      have hfS : f ∈ S := (Finset.mem_filter.mp hf).1
      have hsum : (∑ i : Fin (k + 1), (f i).val) ≤ m + 1 := (Finset.mem_filter.mp hfS).2
      rw [Fin.sum_univ_succ] at hsum
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [tailFn]
      omega
    have hA_card : A.card ≤ (boundedSeqs k (m + 1)).card :=
      Finset.card_le_card_of_injOn tailFn hA_mem hA_inj
    let shrink : (Fin (k + 1) → Fin (m + 2)) → (Fin (k + 1) → Fin (m + 1)) :=
      fun f j =>
        let v := if j = 0 then (f 0).val - 1 else (f j).val
        if hv : v < m + 1 then ⟨v, hv⟩ else 0
    have hB_sum_tail : ∀ f ∈ B, ∑ i : Fin k, (f i.succ).val ≤ m := by
      intro f hf
      have hfS : f ∈ S := (Finset.mem_filter.mp hf).1
      have hf0 : ¬ (f 0).val = 0 := (Finset.mem_filter.mp hf).2
      have hsum : (∑ i : Fin (k + 1), (f i).val) ≤ m + 1 := (Finset.mem_filter.mp hfS).2
      rw [Fin.sum_univ_succ] at hsum
      omega
    have hB_val : ∀ f ∈ B, ∀ j : Fin (k + 1),
        (shrink f j).val = if j = 0 then (f 0).val - 1 else (f j).val := by
      intro f hf j
      have htail := hB_sum_tail f hf
      have hjv : (if j = 0 then (f 0).val - 1 else (f j).val) < m + 1 := by
        refine Fin.cases ?_ (fun i => ?_) j
        · simp; have := (f 0).isLt; omega
        · simp only [Fin.succ_ne_zero, ↓reduceIte]
          have hi : (f i.succ).val ≤ ∑ x : Fin k, (f x.succ).val :=
            Finset.single_le_sum (f := fun x : Fin k => (f x.succ).val)
              (fun x _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
      dsimp [shrink]
      rw [dite_eq_left hjv]
    have hB_inj : Set.InjOn shrink B := by
      intro f hf g hg hfg
      have hf0 : ¬ (f 0).val = 0 := (Finset.mem_filter.mp hf).2
      have hg0 : ¬ (g 0).val = 0 := (Finset.mem_filter.mp hg).2
      funext j
      have hvj := congrArg (fun x => (x j).val) hfg
      rw [hB_val f hf j, hB_val g hg j] at hvj
      by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte] at hvj; exact Fin.ext (by omega)
      · simp only [hj, ↓reduceIte] at hvj; exact Fin.ext hvj
    have hB_mem : ∀ f ∈ B, shrink f ∈ boundedSeqs (k + 1) m := by
      intro f hf
      have hfS : f ∈ S := (Finset.mem_filter.mp hf).1
      have hf0 : ¬ (f 0).val = 0 := (Finset.mem_filter.mp hf).2
      have hsum : (∑ i : Fin (k + 1), (f i).val) ≤ m + 1 := (Finset.mem_filter.mp hfS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Fin.sum_univ_succ]
      have h0 : (shrink f 0).val = (f 0).val - 1 := by simp [hB_val f hf 0]
      have htail : ∀ i : Fin k, (shrink f i.succ).val = (f i.succ).val := by
        intro i; simp [hB_val f hf i.succ, Fin.succ_ne_zero]
      simp_rw [h0, htail]
      rw [Fin.sum_univ_succ] at hsum
      omega
    have hB_card : B.card ≤ (boundedSeqs (k + 1) m).card :=
      Finset.card_le_card_of_injOn shrink hB_mem hB_inj
    have ihA := boundedSeqs_card_le k (m + 1)
    have ihB := boundedSeqs_card_le (k + 1) m
    have hchoose : (m + 1 + k).choose k + (m + (k + 1)).choose (k + 1) =
        (m + 1 + (k + 1)).choose (k + 1) := by
      have h := Nat.choose_succ_succ (m + 1 + k) k
      have heq1 : m + (k + 1) = m + 1 + k := by omega
      have heq2 : m + 1 + (k + 1) = (m + 1 + k).succ := by omega
      rw [heq1, heq2, h]
    change S.card ≤ (m + 1 + (k + 1)).choose (k + 1)
    omega

private lemma boundedSeqs_le_pow (m : ℕ) : (boundedSeqs (2 * m) m).card ≤ 2 ^ (3 * m) := by
  have h1 := boundedSeqs_card_le (2 * m) m
  have h2 : (m + 2 * m).choose (2 * m) ≤ ∑ i ∈ Finset.range (3 * m + 1), (3 * m).choose i := by
    rw [show m + 2 * m = 3 * m by omega]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at h2
  exact le_trans h1 h2

private lemma count_inj_hash (N m : ℕ) (U : Finset (Fin N)) (hU : U.card = m)
    (hN : m ≤ N) :
    (2 * m) ^ N ≤ 2 ^ m *
      ((Finset.univ : Finset (Fin N → Fin (2 * m))).filter
        (fun h => Set.InjOn h (U : Set (Fin N)))).card := by
  classical
  let α := {v : Fin N // v ∈ U}
  let β := {v : Fin N // v ∉ U}
  let S_inj := {h : Fin N → Fin (2 * m) // Set.InjOn h (U : Set (Fin N))}
  let T_inj := (α ↪ Fin (2 * m)) × (β → Fin (2 * m))
  let e2 : S_inj ≃ T_inj :=
    { toFun := fun ⟨h, hh⟩ =>
        (⟨fun a => h a.1, fun a b hab => Subtype.ext (hh a.2 b.2 hab)⟩, fun b => h b.1)
      invFun := fun ⟨f, g⟩ =>
        ⟨fun v => if hv : v ∈ U then f ⟨v, hv⟩ else g ⟨v, hv⟩, by
          intro x hx y hy hxy
          have hx' : x ∈ U := hx
          have hy' : y ∈ U := hy
          simp only [hx', hy', ↓reduceDIte] at hxy
          exact congrArg Subtype.val (f.injective hxy)⟩
      left_inv := by
        intro ⟨h, hh⟩
        refine Subtype.ext (funext fun v => ?_)
        by_cases hv : v ∈ U
        · simp [hv]; rfl
        · simp [hv]
      right_inv := by
        intro ⟨f, g⟩
        ext x <;> simp [x.2] }
  have hcard_filter :
      ((Finset.univ : Finset (Fin N → Fin (2 * m))).filter
        (fun h => Set.InjOn h (U : Set (Fin N)))).card = Fintype.card S_inj := by
    rw [Fintype.card_subtype]
  have hcard_S : Fintype.card S_inj = Fintype.card T_inj := Fintype.card_congr e2
  have hcard_α : Fintype.card α = m := by
    rw [Fintype.card_coe, hU]
  have hcard_β : Fintype.card β = N - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hU]
  have hcard_T : Fintype.card T_inj = (2 * m).descFactorial m * (2 * m) ^ (N - m) := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin,
      hcard_α, hcard_β]
  have hdesc : (2 * m) ^ m ≤ 2 ^ m * (2 * m).descFactorial m := by
    rw [Nat.descFactorial_eq_prod_range]
    have h2m : 2 ^ m = ∏ _i ∈ Finset.range m, 2 := by simp
    have hpow : (2 * m) ^ m = ∏ _i ∈ Finset.range m, (2 * m) := by simp
    rw [h2m, hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i hi => ?_
    rw [Finset.mem_range] at hi
    omega
  rw [hcard_filter, hcard_S, hcard_T]
  calc
    (2 * m) ^ N = (2 * m) ^ m * (2 * m) ^ (N - m) := by
      rw [← pow_add, Nat.add_sub_of_le hN]
    _ ≤ (2 ^ m * (2 * m).descFactorial m) * (2 * m) ^ (N - m) :=
      Nat.mul_le_mul_right _ hdesc
    _ = 2 ^ m * ((2 * m).descFactorial m * (2 * m) ^ (N - m)) := by ring

private lemma greedy_hash_step (N m : ℕ) (hm : 1 ≤ m) (hN : m ≤ N)
    (B : Finset (Finset (Fin N))) (hB : ∀ U ∈ B, U.card = m) :
    ∃ h : Fin N → Fin (2 * m),
      2 ^ m * (B.filter (fun U : Finset (Fin N) => ¬ Set.InjOn h (U : Set (Fin N)))).card ≤
        (2 ^ m - 1) * B.card := by
  classical
  by_cases hBempty : B = ∅
  · refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    simp [hBempty]
  · let F : Finset (Fin N → Fin (2 * m)) := Finset.univ
    have hF_nonempty : F.Nonempty := ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
    have hF_card : F.card = (2 * m) ^ N := by simp [F]
    have hsum_comm :
        ∑ h ∈ F, (B.filter (fun U : Finset (Fin N) => Set.InjOn h (U : Set (Fin N)))).card =
          ∑ U ∈ B, (F.filter (fun h => Set.InjOn h (U : Set (Fin N)))).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hsum_lb : B.card * F.card ≤
        2 ^ m * ∑ h ∈ F, (B.filter (fun U : Finset (Fin N) => Set.InjOn h (U : Set (Fin N)))).card := by
      rw [hsum_comm, Finset.mul_sum]
      calc
        B.card * F.card = ∑ _U ∈ B, F.card := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ U ∈ B, 2 ^ m * (F.filter (fun h => Set.InjOn h (U : Set (Fin N)))).card := by
          refine Finset.sum_le_sum ?_
          intro U hUB
          rw [hF_card]
          exact count_inj_hash N m U (hB U hUB) hN
    have hex : ∃ h ∈ F, B.card ≤
        2 ^ m * (B.filter (fun U : Finset (Fin N) => Set.InjOn h (U : Set (Fin N)))).card := by
      by_contra hno
      push Not at hno
      have hlt : ∑ h ∈ F, (2 ^ m * (B.filter (fun U : Finset (Fin N) => Set.InjOn h (U : Set (Fin N)))).card) <
          ∑ _h ∈ F, B.card := Finset.sum_lt_sum_of_nonempty hF_nonempty hno
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm F.card B.card] at hlt
      omega
    rcases hex with ⟨h, _, hh⟩
    refine ⟨h, ?_⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := B)
      (fun U : Finset (Fin N) => Set.InjOn h (U : Set (Fin N)))
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hmul : 2 ^ m * (B.filter (fun U : Finset (Fin N) => Set.InjOn h (U : Set (Fin N)))).card +
        2 ^ m * (B.filter (fun U : Finset (Fin N) => ¬ Set.InjOn h (U : Set (Fin N)))).card =
        2 ^ m * B.card := by
      rw [← mul_add, hsplit]
    have hsub : 2 ^ m * B.card - B.card = (2 ^ m - 1) * B.card := by
      rw [Nat.mul_sub_right_distrib, one_mul]
    omega

private lemma greedy_hash_steps (N m : ℕ) (hm : 1 ≤ m) (hN : m ≤ N) :
    ∀ (k : ℕ) (B : Finset (Finset (Fin N))), (∀ U ∈ B, U.card = m) →
      ∃ H : Finset (Fin N → Fin (2 * m)), H.card ≤ k ∧
        (2 ^ m) ^ k * (B.filter (fun U : Finset (Fin N) => ∀ h ∈ H, ¬ Set.InjOn h (U : Set (Fin N)))).card ≤
          (2 ^ m - 1) ^ k * B.card
  | 0, B, _ => ⟨∅, by simp⟩
  | k + 1, B, hB => by
    classical
    rcases greedy_hash_step N m hm hN B hB with ⟨h, hh⟩
    let B' := B.filter (fun U : Finset (Fin N) => ¬ Set.InjOn h (U : Set (Fin N)))
    have hB' : ∀ U ∈ B', U.card = m := fun U hU => hB U (Finset.mem_filter.mp hU).1
    rcases greedy_hash_steps N m hm hN k B' hB' with ⟨H, hHcard, hHrem⟩
    refine ⟨insert h H, ?_, ?_⟩
    · exact le_trans (Finset.card_insert_le h H) (by omega)
    · have heq : B.filter (fun U : Finset (Fin N) => ∀ g ∈ insert h H, ¬ Set.InjOn g (U : Set (Fin N))) =
          B'.filter (fun U : Finset (Fin N) => ∀ g ∈ H, ¬ Set.InjOn g (U : Set (Fin N))) := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_insert, B']
        constructor
        · rintro ⟨hUB, hall⟩
          exact ⟨⟨hUB, hall h (Or.inl rfl)⟩, fun g hg => hall g (Or.inr hg)⟩
        · rintro ⟨⟨hUB, hhU⟩, hall⟩
          refine ⟨hUB, ?_⟩
          rintro g (rfl | hg)
          · exact hhU
          · exact hall g hg
      rw [heq, pow_succ', pow_succ']
      calc
        2 ^ m * (2 ^ m) ^ k *
            (B'.filter (fun U : Finset (Fin N) => ∀ g ∈ H, ¬ Set.InjOn g (U : Set (Fin N)))).card
            = 2 ^ m * ((2 ^ m) ^ k *
                (B'.filter (fun U : Finset (Fin N) => ∀ g ∈ H, ¬ Set.InjOn g (U : Set (Fin N)))).card) := by ring
        _ ≤ 2 ^ m * ((2 ^ m - 1) ^ k * B'.card) := Nat.mul_le_mul_left _ hHrem
        _ = (2 ^ m - 1) ^ k * (2 ^ m * B'.card) := by ring
        _ ≤ (2 ^ m - 1) ^ k * ((2 ^ m - 1) * B.card) := Nat.mul_le_mul_left _ hh
        _ = (2 ^ m - 1) * (2 ^ m - 1) ^ k * B.card := by ring

private lemma greedy_hash_batch (N m : ℕ) (hm : 1 ≤ m) (hN : m ≤ N)
    (B : Finset (Finset (Fin N))) (hB : ∀ U ∈ B, U.card = m) :
    ∃ H : Finset (Fin N → Fin (2 * m)), H.card ≤ 2 ^ m ∧
      2 * (B.filter (fun U : Finset (Fin N) => ∀ h ∈ H, ¬ Set.InjOn h (U : Set (Fin N)))).card ≤ B.card := by
  rcases greedy_hash_steps N m hm hN (2 ^ m) B hB with ⟨H, hHcard, hHrem⟩
  refine ⟨H, hHcard, ?_⟩
  have h2pow : 2 * (2 ^ m - 1) ^ (2 ^ m) ≤ (2 ^ m) ^ (2 ^ m) :=
    two_mul_pred_pow_le_pow (2 ^ m) Nat.one_le_two_pow
  have hpos : 0 < (2 ^ m) ^ (2 ^ m) := pow_pos (by positivity) _
  have hmul : (2 ^ m) ^ (2 ^ m) *
      (2 * (B.filter (fun U : Finset (Fin N) => ∀ h ∈ H, ¬ Set.InjOn h (U : Set (Fin N)))).card) ≤
      (2 ^ m) ^ (2 ^ m) * B.card := by
    calc
      (2 ^ m) ^ (2 ^ m) *
          (2 * (B.filter (fun U : Finset (Fin N) => ∀ h ∈ H, ¬ Set.InjOn h (U : Set (Fin N)))).card)
          = 2 * ((2 ^ m) ^ (2 ^ m) *
              (B.filter (fun U : Finset (Fin N) => ∀ h ∈ H, ¬ Set.InjOn h (U : Set (Fin N)))).card) := by ring
      _ ≤ 2 * ((2 ^ m - 1) ^ (2 ^ m) * B.card) := Nat.mul_le_mul_left 2 hHrem
      _ = (2 * (2 ^ m - 1) ^ (2 ^ m)) * B.card := by ring
      _ ≤ (2 ^ m) ^ (2 ^ m) * B.card := Nat.mul_le_mul_right _ h2pow
  exact Nat.le_of_mul_le_mul_left hmul hpos

private lemma greedy_hash_iter (N m : ℕ) (hm : 1 ≤ m) (hN : m ≤ N) :
    ∀ (k : ℕ) (B : Finset (Finset (Fin N))), (∀ U ∈ B, U.card = m) →
      ∃ H : Finset (Fin N → Fin (2 * m)), H.card ≤ k * 2 ^ m ∧
        2 ^ k * (B.filter (fun U : Finset (Fin N) => ∀ h ∈ H, ¬ Set.InjOn h (U : Set (Fin N)))).card ≤ B.card
  | 0, B, _ => ⟨∅, by simp⟩
  | k + 1, B, hB => by
    classical
    rcases greedy_hash_batch N m hm hN B hB with ⟨H1, hH1card, hH1rem⟩
    let B' := B.filter (fun U : Finset (Fin N) => ∀ h ∈ H1, ¬ Set.InjOn h (U : Set (Fin N)))
    have hB' : ∀ U ∈ B', U.card = m := fun U hU => hB U (Finset.mem_filter.mp hU).1
    rcases greedy_hash_iter N m hm hN k B' hB' with ⟨H2, hH2card, hH2rem⟩
    refine ⟨H1 ∪ H2, ?_, ?_⟩
    · calc
        (H1 ∪ H2).card ≤ H1.card + H2.card := Finset.card_union_le H1 H2
        _ ≤ 2 ^ m + k * 2 ^ m := Nat.add_le_add hH1card hH2card
        _ = (k + 1) * 2 ^ m := by ring
    · have heq : B.filter (fun U : Finset (Fin N) => ∀ h ∈ H1 ∪ H2, ¬ Set.InjOn h (U : Set (Fin N))) =
          B'.filter (fun U : Finset (Fin N) => ∀ h ∈ H2, ¬ Set.InjOn h (U : Set (Fin N))) := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_union, B']
        constructor
        · rintro ⟨hUB, hall⟩
          exact ⟨⟨hUB, fun h hh => hall h (Or.inl hh)⟩, fun h hh => hall h (Or.inr hh)⟩
        · rintro ⟨⟨hUB, h1⟩, h2⟩
          refine ⟨hUB, ?_⟩
          rintro h (hh | hh)
          · exact h1 h hh
          · exact h2 h hh
      rw [heq, pow_succ']
      calc
        2 * 2 ^ k * (B'.filter (fun U : Finset (Fin N) => ∀ h ∈ H2, ¬ Set.InjOn h (U : Set (Fin N)))).card
            = 2 * (2 ^ k *
                (B'.filter (fun U : Finset (Fin N) => ∀ h ∈ H2, ¬ Set.InjOn h (U : Set (Fin N)))).card) := by ring
        _ ≤ 2 * B'.card := Nat.mul_le_mul_left 2 hH2rem
        _ ≤ B.card := hH1rem

private lemma exists_hash_family (N m : ℕ) (hm : 1 ≤ m) :
    ∃ H : Finset (Fin N → Fin (2 * m)),
      H.card ≤ 2 ^ m * (1 + m * (1 + Nat.log 2 (N + 1))) ∧
      ∀ U : Finset (Fin N), U.card ≤ m → ∃ h ∈ H, Set.InjOn h (U : Set (Fin N)) := by
  classical
  by_cases hNm : N ≤ m
  · let h0 : Fin N → Fin (2 * m) := fun v => ⟨v.val, by omega⟩
    refine ⟨{h0}, ?_, ?_⟩
    · have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 : 1 ≤ 1 + m * (1 + Nat.log 2 (N + 1)) := by omega
      simp only [Finset.card_singleton]
      exact Nat.mul_pos h1 h2
    · intro U _
      refine ⟨h0, Finset.mem_singleton_self h0, ?_⟩
      intro x _ y _ hxy
      exact Fin.ext (by simpa [h0] using congrArg Fin.val hxy)
  · have hN : m ≤ N := by omega
    let B0 : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard m
    have hB0 : ∀ U ∈ B0, U.card = m := fun U hU => (Finset.mem_powersetCard.mp hU).2
    let L := m * (1 + Nat.log 2 (N + 1))
    rcases greedy_hash_iter N m hm hN L B0 hB0 with ⟨H, hHcard, hHrem⟩
    have hB0_card : B0.card = N.choose m := by
      simp [B0, Finset.card_powersetCard]
    have hlog : N < 2 ^ (1 + Nat.log 2 (N + 1)) := by
      have hlt := Nat.lt_pow_succ_log_self one_lt_two (N + 1)
      rw [Nat.succ_eq_add_one, add_comm (Nat.log 2 (N + 1)) 1] at hlt
      omega
    have hpow : B0.card < 2 ^ L := by
      have hm0 : m ≠ 0 := by omega
      have h1 : B0.card ≤ N ^ m := by
        rw [hB0_card]
        exact Nat.choose_le_pow N m
      have h2 : N ^ m < (2 ^ (1 + Nat.log 2 (N + 1))) ^ m := Nat.pow_lt_pow_left hlog hm0
      rw [← pow_mul, mul_comm (1 + Nat.log 2 (N + 1)) m] at h2
      exact lt_of_le_of_lt h1 h2
    have hrem_zero :
        (B0.filter (fun U : Finset (Fin N) => ∀ h ∈ H, ¬ Set.InjOn h (U : Set (Fin N)))).card = 0 := by
      by_contra hne
      have h1 : 1 ≤
          (B0.filter (fun U : Finset (Fin N) => ∀ h ∈ H, ¬ Set.InjOn h (U : Set (Fin N)))).card :=
        Nat.pos_of_ne_zero hne
      have h2 : 2 ^ L ≤ 2 ^ L *
          (B0.filter (fun U : Finset (Fin N) => ∀ h ∈ H, ¬ Set.InjOn h (U : Set (Fin N)))).card :=
        Nat.le_mul_of_pos_right _ h1
      omega
    have hrem_empty :
        B0.filter (fun U : Finset (Fin N) => ∀ h ∈ H, ¬ Set.InjOn h (U : Set (Fin N))) = ∅ :=
      Finset.card_eq_zero.mp hrem_zero
    refine ⟨H, ?_, ?_⟩
    · calc
        H.card ≤ L * 2 ^ m := hHcard
        _ = 2 ^ m * L := by ring
        _ ≤ 2 ^ m * (1 + L) := Nat.mul_le_mul_left _ (by omega)
    · intro U hU
      have hU_ext : ∃ U' : Finset (Fin N), U ⊆ U' ∧ U'.card = m := by
        have hF : m ≤ Fintype.card (Fin N) := by simpa using hN
        exact Finset.exists_superset_card_eq hU hF
      rcases hU_ext with ⟨U', hUU', hU'card⟩
      have hU'B0 : U' ∈ B0 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U', hU'card⟩
      have hnot : ¬ (∀ h ∈ H, ¬ Set.InjOn h (U' : Set (Fin N))) := by
        intro hall
        have hmem : U' ∈ B0.filter (fun U : Finset (Fin N) => ∀ h ∈ H, ¬ Set.InjOn h (U : Set (Fin N))) :=
          Finset.mem_filter.mpr ⟨hU'B0, hall⟩
        rw [hrem_empty] at hmem
        exact Finset.notMem_empty U' hmem
      push Not at hnot
      rcases hnot with ⟨h, hhH, hh_inj⟩
      exact ⟨h, hhH, hh_inj.mono hUU'⟩

private lemma price_gt_of_card_gt
    (N Δ s b : ℕ) (hb : b ≤ s * (s + 1) / 2)
    (G : Finset (Finset (Fin N)))
    (hΔ : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v, w} : Finset (Fin N)) ∈ G)).card ≤ Δ)
    (A : Finset (Fin N)) (hA : s + Δ + 1 < A.card) :
    b < 1 + A.card + (A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)).card := by
  let P2 := A.powerset.filter (fun e => e.card = 2)
  let NE := A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)
  let E := A.powerset.filter (fun e => e.card = 2 ∧ e ∈ G)
  have hP2_card : P2.card = A.card.choose 2 := by
    rw [show P2 = A.powersetCard 2 by ext e; simp [P2, Finset.mem_powersetCard]]
    exact Finset.card_powersetCard 2 A
  have hsplit_P2 : NE.card + E.card = P2.card := by
    have h1 : NE = P2.filter (fun e => e ∉ G) := by
      ext e; simp [NE, P2, and_assoc]
    have h2 : E = P2.filter (fun e => e ∈ G) := by
      ext e; simp [E, P2, and_assoc]
    rw [h1, h2, add_comm]
    exact Finset.card_filter_add_card_filter_not (s := P2) (fun e => e ∈ G)
  have h2_P2 : 2 * P2.card = A.card * (A.card - 1) := by
    rw [hP2_card, Nat.choose_two_right]
    have heven : 2 ∣ A.card * (A.card - 1) := Nat.even_mul_pred_self A.card |>.two_dvd
    exact Nat.mul_div_cancel' heven
  have h2_E : 2 * E.card ≤ Δ * A.card := by
    have hsum1 : 2 * E.card = ∑ e ∈ E, e.card := by
      have : ∀ e ∈ E, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2.1
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum2 : ∑ e ∈ E, e.card = ∑ e ∈ E, ∑ v ∈ A, (if v ∈ e then 1 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro e he
      have heA : e ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp he).1
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr heA]
    have hsum3 : ∑ e ∈ E, ∑ v ∈ A, (if v ∈ e then 1 else 0) =
        ∑ v ∈ A, (E.filter (fun e => v ∈ e)).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro v _
      rw [Finset.card_filter]
    have hdeg_v : ∀ v ∈ A, (E.filter (fun e => v ∈ e)).card ≤ Δ := by
      intro v _
      let nbrs := (Finset.univ : Finset (Fin N)).filter (fun w => ({v, w} : Finset (Fin N)) ∈ G)
      have hsub : E.filter (fun e => v ∈ e) ⊆ nbrs.image (fun w => ({v, w} : Finset (Fin N))) := by
        intro e he
        have heE : e ∈ E := (Finset.mem_filter.mp he).1
        have hv : v ∈ e := (Finset.mem_filter.mp he).2
        have heG : e ∈ G := (Finset.mem_filter.mp heE).2.2
        have he2 : e.card = 2 := (Finset.mem_filter.mp heE).2.1
        rcases Finset.card_eq_two.mp he2 with ⟨x, y, _, rfl⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [Finset.mem_image]
        rcases hv with hvx | hvy
        · refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, ?_⟩
          · rw [hvx]; exact heG
          · rw [hvx]
        · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, ?_⟩
          · rw [hvy, Finset.pair_comm]; exact heG
          · rw [hvy, Finset.pair_comm]
      have hc1 : (E.filter (fun e => v ∈ e)).card ≤
          (nbrs.image (fun w => ({v, w} : Finset (Fin N)))).card := Finset.card_le_card hsub
      have hc2 : (nbrs.image (fun w => ({v, w} : Finset (Fin N)))).card ≤ nbrs.card :=
        Finset.card_image_le
      exact le_trans hc1 (le_trans hc2 (hΔ v))
    calc
      2 * E.card = ∑ v ∈ A, (E.filter (fun e => v ∈ e)).card := by rw [hsum1, hsum2, hsum3]
      _ ≤ ∑ _v ∈ A, Δ := Finset.sum_le_sum hdeg_v
      _ = Δ * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2b : 2 * b ≤ s * (s + 1) := by
    calc
      2 * b ≤ 2 * (s * (s + 1) / 2) := Nat.mul_le_mul_left 2 hb
      _ ≤ s * (s + 1) := Nat.mul_div_le _ 2
  have hk_mul : s * (s + 1) + Δ * A.card ≤ A.card * (A.card + 1) := by
    have h1 : s ≤ A.card := by omega
    have h2 : s + 1 + Δ ≤ A.card + 1 := by omega
    nlinarith
  have h2_price : 2 * (1 + A.card + NE.card) + 2 * E.card = 2 + A.card * (A.card + 1) := by
    have hAk : 2 * A.card + A.card * (A.card - 1) = A.card * (A.card + 1) := by
      rcases A.card with _ | k
      · omega
      · simp; ring
    calc
      2 * (1 + A.card + NE.card) + 2 * E.card
          = 2 + 2 * A.card + 2 * (NE.card + E.card) := by ring
      _ = 2 + 2 * A.card + 2 * P2.card := by rw [hsplit_P2]
      _ = 2 + 2 * A.card + A.card * (A.card - 1) := by rw [h2_P2]
      _ = 2 + (2 * A.card + A.card * (A.card - 1)) := by ring
      _ = 2 + A.card * (A.card + 1) := by rw [hAk]
  change b < 1 + A.card + NE.card
  omega

private lemma cross_price_eq (N : ℕ)
    (G : Finset (Finset (Fin N)))
    (X Y : Finset (Fin N)) (hXY : Disjoint X Y) :
    let NE := fun A : Finset (Fin N) => A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)
    let degX := fun v : Fin N => (X.filter (fun x => ({x, v} : Finset (Fin N)) ∈ G)).card
    (1 + (X ∪ Y).card + (NE (X ∪ Y)).card) + ∑ y ∈ Y, degX y =
      1 + X.card + Y.card + (NE X).card + (NE Y).card + X.card * Y.card := by
  intro NE degX
  have hcard : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint hXY
  let Cross := (NE (X ∪ Y)).filter (fun e => ¬ e ⊆ X ∧ ¬ e ⊆ Y)
  have hNE_disj : Disjoint (NE X) (NE Y) := by
    rw [Finset.disjoint_left]
    intro e heX heY
    have he1 : e ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp heX).1
    have he2 : e ⊆ Y := Finset.mem_powerset.mp (Finset.mem_filter.mp heY).1
    have hcard2 : e.card = 2 := (Finset.mem_filter.mp heX).2.1
    have hempty : e = ∅ := Finset.subset_empty.mp (Finset.subset_inter he1 he2 |>.trans
      (by rw [Finset.disjoint_iff_inter_eq_empty.mp hXY]))
    rw [hempty, Finset.card_empty] at hcard2
    omega
  have hNE_part : NE (X ∪ Y) = NE X ∪ NE Y ∪ Cross := by
    ext e
    simp only [Finset.mem_union, Cross, Finset.mem_filter, NE, Finset.mem_powerset]
    constructor
    · rintro ⟨heXY, he2, heG⟩
      by_cases hx : e ⊆ X
      · exact Or.inl (Or.inl ⟨hx, he2, heG⟩)
      · by_cases hy : e ⊆ Y
        · exact Or.inl (Or.inr ⟨hy, he2, heG⟩)
        · exact Or.inr ⟨⟨heXY, he2, heG⟩, hx, hy⟩
    · rintro ((⟨hx, he2, heG⟩ | ⟨hy, he2, heG⟩) | ⟨⟨heXY, he2, heG⟩, _, _⟩)
      · exact ⟨hx.trans Finset.subset_union_left, he2, heG⟩
      · exact ⟨hy.trans Finset.subset_union_right, he2, heG⟩
      · exact ⟨heXY, he2, heG⟩
  have hDisj_XY_Cross : Disjoint (NE X ∪ NE Y) Cross := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hC := (Finset.mem_filter.mp he2).2
    rw [Finset.mem_union] at he1
    rcases he1 with h | h
    · exact hC.1 (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1)
    · exact hC.2 (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1)
  have hNE_card : (NE (X ∪ Y)).card = (NE X).card + (NE Y).card + Cross.card := by
    rw [hNE_part, Finset.card_union_of_disjoint hDisj_XY_Cross,
      Finset.card_union_of_disjoint hNE_disj]
  let P_ne := (X ×ˢ Y).filter (fun p : Fin N × Fin N => ({p.1, p.2} : Finset (Fin N)) ∉ G)
  let P_eq := (X ×ˢ Y).filter (fun p : Fin N × Fin N => ({p.1, p.2} : Finset (Fin N)) ∈ G)
  have hCross_eq : Cross.card = P_ne.card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin N))) ?_ ?_ ?_ |>.symm
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpXY := Finset.mem_product.mp hp'.1
      have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hXY hpXY.1 (h ▸ hpXY.2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, hp'.2⟩, ?_, ?_⟩
      · intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_union_left _ hpXY.1
        · exact Finset.mem_union_right _ hpXY.2
      · exact Finset.card_pair hne
      · intro hsub
        exact Finset.disjoint_left.mp hXY (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hpXY.2
      · intro hsub
        exact Finset.disjoint_left.mp hXY hpXY.1 (hsub (Finset.mem_insert_self _ _))
    · intro p1 hp1 p2 hp2 heq
      have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
      have h2 := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
      have hp1_mem : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin N)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have hp1_mem2 : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin N)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [Finset.mem_insert, Finset.mem_singleton] at hp1_mem hp1_mem2
      have hx : p1.1 = p2.1 := by
        rcases hp1_mem with h | h
        · exact h
        · exfalso; exact Finset.disjoint_left.mp hXY h1.1 (h ▸ h2.2)
      have hy : p1.2 = p2.2 := by
        rcases hp1_mem2 with h | h
        · exfalso; exact Finset.disjoint_left.mp hXY (h ▸ h2.1) h1.2
        · exact h
      exact Prod.ext hx hy
    · intro e he
      have he1 := Finset.mem_filter.mp he
      have heNE := Finset.mem_filter.mp he1.1
      have heXY : e ⊆ X ∪ Y := Finset.mem_powerset.mp heNE.1
      have he2 : e.card = 2 := heNE.2.1
      have heG : e ∉ G := heNE.2.2
      rcases Finset.card_eq_two.mp he2 with ⟨a, b, _, rfl⟩
      have ha : a ∈ X ∪ Y := heXY (Finset.mem_insert_self _ _)
      have hb : b ∈ X ∪ Y := heXY (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [Finset.mem_union] at ha hb
      rcases ha with haX | haY
      · have hbY : b ∈ Y := by
          rcases hb with hbX | hbY
          · exfalso; apply he1.2.1
            intro z hz
            rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · exact hbY
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haX, hbY⟩, heG⟩, rfl⟩
      · have hbX : b ∈ X := by
          rcases hb with hbX | hbY
          · exact hbX
          · exfalso; apply he1.2.2
            intro z hz
            rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
        refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbX, haY⟩, ?_⟩, ?_⟩
        · dsimp only; rw [Finset.pair_comm b a]; exact heG
        · dsimp only; rw [Finset.pair_comm b a]
  have hP_sum : P_ne.card + P_eq.card = X.card * Y.card := by
    have h1 : P_ne.card + P_eq.card = (X ×ˢ Y).card := by
      rw [add_comm]
      exact Finset.card_filter_add_card_filter_not (s := X ×ˢ Y)
        (fun p : Fin N × Fin N => ({p.1, p.2} : Finset (Fin N)) ∈ G)
    rw [h1, Finset.card_product]
  have hP_eq_deg : P_eq.card = ∑ y ∈ Y, degX y := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl ?_
    intro y _
    dsimp [degX]
    rw [Finset.card_filter]
  rw [hcard, hNE_card, hCross_eq]
  omega

private lemma main_core
    (N Δ s b : ℕ) (hb : b ≤ s * (s + 1) / 2)
    (G : Finset (Finset (Fin N)))
    (hΔ : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v, w} : Finset (Fin N)) ∈ G)).card ≤ Δ)
    (S : Finset (Fin N)) :
    let price := fun A : Finset (Fin N) => 1 + A.card +
      (A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)).card
    let m := (Δ + 1) * (s + Δ + 1)
    ∃ M : ℕ,
      M ≤ 2 + 2 ^ (6 * m) * (1 + m * (1 + Nat.log 2 (N + 1))) ∧
      ∃ L R : Fin M → Finset (Fin N) → Prop,
        ∀ X Y : Finset (Fin N), X ⊆ S → Disjoint S Y →
          (b < price (X ∪ Y) ↔ ∃ i, L i X ∧ R i Y) := by
  intro price m
  let t := s + Δ + 1
  have hm_ge : 1 ≤ m := by
    dsimp [m]
    exact Nat.mul_pos (by omega) (by omega)
  have ht_le_m : t ≤ m := by
    dsimp [t, m]
    calc
      s + Δ + 1 = 1 * (s + Δ + 1) := by ring
      _ ≤ (Δ + 1) * (s + Δ + 1) := Nat.mul_le_mul_right _ (by omega)
  rcases exists_hash_family N m hm_ge with ⟨H, hH_card, hH_inj⟩
  let A_set := Finset.range (t + 1)
  let E_set := Finset.range (t * (t - 1) / 2 + 1)
  let W_set := boundedSeqs (2 * m) m
  let Cert := H ×ˢ (A_set ×ˢ (E_set ×ˢ W_set))
  let M := 2 + Cert.card
  have hA_card : A_set.card ≤ 2 ^ m := by
    rw [Finset.card_range]
    exact le_trans (by omega) (le_two_pow_self m)
  have hE_card : E_set.card ≤ 2 ^ m := by
    rw [Finset.card_range]
    have h1 : t * (t - 1) / 2 ≤ m * (m - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul ht_le_m (by omega))
    exact le_trans (by omega) (mul_pred_div_two_add_one_le_pow m hm_ge)
  have hW_card : W_set.card ≤ 2 ^ (3 * m) := boundedSeqs_le_pow m
  have hCert_card : Cert.card ≤ 2 ^ (6 * m) * (1 + m * (1 + Nat.log 2 (N + 1))) := by
    have hprod : Cert.card = H.card * (A_set.card * (E_set.card * W_set.card)) := by
      simp [Cert, Finset.card_product]
    have h6m : 2 ^ (6 * m) = 2 ^ m * (2 ^ m * (2 ^ m * 2 ^ (3 * m))) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [hprod]
    calc
      H.card * (A_set.card * (E_set.card * W_set.card))
          ≤ (2 ^ m * (1 + m * (1 + Nat.log 2 (N + 1)))) * (2 ^ m * (2 ^ m * 2 ^ (3 * m))) :=
            Nat.mul_le_mul hH_card (Nat.mul_le_mul hA_card (Nat.mul_le_mul hE_card hW_card))
      _ = (2 ^ m * (2 ^ m * (2 ^ m * 2 ^ (3 * m)))) * (1 + m * (1 + Nat.log 2 (N + 1))) := by ring
      _ = 2 ^ (6 * m) * (1 + m * (1 + Nat.log 2 (N + 1))) := by rw [h6m]
  let NE : Finset (Fin N) → Finset (Finset (Fin N)) :=
    fun A => A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)
  let degX : Finset (Fin N) → Fin N → ℕ :=
    fun X v => (X.filter (fun x => ({x, v} : Finset (Fin N)) ∈ G)).card
  let outN : Finset (Fin N) → Finset (Fin N) :=
    fun X => (Finset.univ : Finset (Fin N)).filter (fun v => v ∉ S ∧ 0 < degX X v)
  let hist : (Fin N → Fin (2 * m)) → Finset (Fin N) → (Fin (2 * m) → Fin (m + 1)) :=
    fun h X c =>
      let val := ∑ v ∈ (outN X).filter (fun v => h v = c), degX X v
      if hv : val < m + 1 then ⟨val, hv⟩ else 0
  let equivC := Cert.equivFin
  let L : Fin M → Finset (Fin N) → Prop := fun i X =>
    if hi0 : i.val = 0 then t < X.card
    else if hi1 : i.val = 1 then True
    else
      let c := (equivC.symm ⟨i.val - 2, by omega⟩).1
      let h := c.1
      let a := c.2.1
      let eX := c.2.2.1
      let w := c.2.2.2
      X.card ≤ t ∧ X.card = a ∧ (NE X).card = eX ∧ hist h X = w
  let R : Fin M → Finset (Fin N) → Prop := fun i Y =>
    if hi0 : i.val = 0 then True
    else if hi1 : i.val = 1 then t < Y.card
    else
      let c := (equivC.symm ⟨i.val - 2, by omega⟩).1
      let h := c.1
      let a := c.2.1
      let eX := c.2.2.1
      let w := c.2.2.2
      Y.card ≤ t ∧ b + (∑ y ∈ Y, (w (h y)).val) < 1 + a + Y.card + eX + (NE Y).card + a * Y.card
  have hdeg_sum_le : ∀ X : Finset (Fin N), ∑ v ∈ outN X, degX X v ≤ Δ * X.card := by
    intro X
    have hsub : ∑ v ∈ outN X, degX X v ≤ ∑ v : Fin N, degX X v :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hcomm : ∑ v : Fin N, degX X v =
        ∑ x ∈ X, ((Finset.univ : Finset (Fin N)).filter (fun v => ({x, v} : Finset (Fin N)) ∈ G)).card := by
      simp_rw [degX, Finset.card_filter]
      exact Finset.sum_comm
    have hle : ∑ x ∈ X, ((Finset.univ : Finset (Fin N)).filter (fun v => ({x, v} : Finset (Fin N)) ∈ G)).card ≤
        ∑ _x ∈ X, Δ := Finset.sum_le_sum (fun x _ => hΔ x)
    calc
      ∑ v ∈ outN X, degX X v ≤ ∑ v : Fin N, degX X v := hsub
      _ = ∑ x ∈ X, ((Finset.univ : Finset (Fin N)).filter (fun v => ({x, v} : Finset (Fin N)) ∈ G)).card := hcomm
      _ ≤ ∑ _x ∈ X, Δ := hle
      _ = Δ * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have houtN_card : ∀ X : Finset (Fin N), (outN X).card ≤ Δ * X.card := by
    intro X
    calc
      (outN X).card = ∑ _v ∈ outN X, 1 := by simp
      _ ≤ ∑ v ∈ outN X, degX X v := by
        refine Finset.sum_le_sum ?_
        intro v hv
        exact (Finset.mem_filter.mp hv).2.2
      _ ≤ Δ * X.card := hdeg_sum_le X
  have hhist_val : ∀ h : Fin N → Fin (2 * m), ∀ X : Finset (Fin N), X.card ≤ t →
      ∀ c : Fin (2 * m), (hist h X c).val = ∑ v ∈ (outN X).filter (fun v => h v = c), degX X v := by
    intro h X hXt c
    have hle : ∑ v ∈ (outN X).filter (fun v => h v = c), degX X v ≤ m := by
      calc
        ∑ v ∈ (outN X).filter (fun v => h v = c), degX X v
            ≤ ∑ v ∈ outN X, degX X v := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ Δ * X.card := hdeg_sum_le X
        _ ≤ Δ * t := Nat.mul_le_mul_left Δ hXt
        _ ≤ (Δ + 1) * t := Nat.mul_le_mul_right t (by omega)
        _ = m := rfl
    dsimp [hist]
    rw [dite_eq_left (by omega)]
  have hhist_sum_le : ∀ h : Fin N → Fin (2 * m), ∀ X : Finset (Fin N), X.card ≤ t →
      (∑ c : Fin (2 * m), (hist h X c).val) ≤ m := by
    intro h X hXt
    rw [Finset.sum_congr rfl (fun c _ => hhist_val h X hXt c)]
    rw [Finset.sum_fiberwise]
    calc
      ∑ v ∈ outN X, degX X v ≤ Δ * X.card := hdeg_sum_le X
      _ ≤ Δ * t := Nat.mul_le_mul_left Δ hXt
      _ ≤ (Δ + 1) * t := Nat.mul_le_mul_right t (by omega)
      _ = m := rfl
  have hhist_sound : ∀ h : Fin N → Fin (2 * m), ∀ X Y : Finset (Fin N),
      X.card ≤ t → Disjoint S Y →
      ∑ y ∈ Y, degX X y ≤ ∑ y ∈ Y, (hist h X (h y)).val := by
    intro h X Y hXt hSY
    refine Finset.sum_le_sum ?_
    intro y hy
    rw [hhist_val h X hXt (h y)]
    by_cases hpos : 0 < degX X y
    · have hyS : y ∉ S := Finset.disjoint_right.mp hSY hy
      have hmem : y ∈ (outN X).filter (fun v => h v = h y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyS, hpos⟩, rfl⟩
      exact Finset.single_le_sum (fun v _ => Nat.zero_le _) hmem
    · omega
  have hhist_exact : ∀ h : Fin N → Fin (2 * m), ∀ X Y : Finset (Fin N),
      X.card ≤ t → Disjoint S Y → Set.InjOn h ((outN X ∪ Y : Finset (Fin N)) : Set (Fin N)) →
      ∑ y ∈ Y, (hist h X (h y)).val = ∑ y ∈ Y, degX X y := by
    intro h X Y hXt hSY hinj
    refine Finset.sum_congr rfl ?_
    intro y hy
    rw [hhist_val h X hXt (h y)]
    have hyS : y ∉ S := Finset.disjoint_right.mp hSY hy
    by_cases hpos : 0 < degX X y
    · have hy_out : y ∈ outN X := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyS, hpos⟩
      have hfilt : (outN X).filter (fun v => h v = h y) = {y} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hv_out, hveq⟩
          exact hinj (Finset.mem_coe.mpr (Finset.mem_union_left _ hv_out))
            (Finset.mem_coe.mpr (Finset.mem_union_right _ hy)) hveq
        · rintro rfl
          exact ⟨hy_out, rfl⟩
      rw [hfilt, Finset.sum_singleton]
    · have hfilt : (outN X).filter (fun v => h v = h y) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hv_out, hveq⟩
        have hvy : v = y := hinj (Finset.mem_coe.mpr (Finset.mem_union_left _ hv_out))
          (Finset.mem_coe.mpr (Finset.mem_union_right _ hy)) hveq
        rw [hvy] at hv_out
        exact hpos (Finset.mem_filter.mp hv_out).2.2
      rw [hfilt, Finset.sum_empty]
      omega
  refine ⟨M, by omega, L, R, ?_⟩
  intro X Y hXS hSY
  have hXY : Disjoint X Y := hSY.mono_left hXS
  have hprice_eq := cross_price_eq N G X Y hXY
  dsimp only at hprice_eq
  have hprice_def : price (X ∪ Y) = 1 + (X ∪ Y).card + (NE (X ∪ Y)).card := rfl
  constructor
  · intro hb_lt
    by_cases hXbig : t < X.card
    · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · simp [L, hXbig]
      · simp [R]
    · by_cases hYbig : t < Y.card
      · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
        · simp [L]
        · simp [R, hYbig]
      · have hXt : X.card ≤ t := by omega
        have hYt : Y.card ≤ t := by omega
        have hunion_card : (outN X ∪ Y).card ≤ m := by
          calc
            (outN X ∪ Y).card ≤ (outN X).card + Y.card := Finset.card_union_le _ _
            _ ≤ Δ * X.card + Y.card := Nat.add_le_add_right (houtN_card X) _
            _ ≤ Δ * t + t := Nat.add_le_add (Nat.mul_le_mul_left Δ hXt) hYt
            _ = m := by dsimp [m, t]; ring
        rcases hH_inj (outN X ∪ Y) hunion_card with ⟨h, hhH, hh_inj⟩
        have ha_mem : X.card ∈ A_set := Finset.mem_range.mpr (by omega)
        have he_le : (NE X).card ≤ t * (t - 1) / 2 := by
          have hsub : NE X ⊆ X.powersetCard 2 := by
            intro e he
            have he1 := Finset.mem_filter.mp he
            exact Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp he1.1, he1.2.1⟩
          calc
            (NE X).card ≤ (X.powersetCard 2).card := Finset.card_le_card hsub
            _ = X.card.choose 2 := Finset.card_powersetCard 2 X
            _ = X.card * (X.card - 1) / 2 := Nat.choose_two_right _
            _ ≤ t * (t - 1) / 2 := Nat.div_le_div_right (Nat.mul_le_mul hXt (by omega))
        have he_mem : (NE X).card ∈ E_set := Finset.mem_range.mpr (by omega)
        have hw_mem : hist h X ∈ W_set := by
          dsimp [W_set, boundedSeqs]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhist_sum_le h X hXt⟩
        let cert := (h, (X.card, ((NE X).card, hist h X)))
        have hcert_mem : cert ∈ Cert :=
          Finset.mem_product.mpr ⟨hhH, Finset.mem_product.mpr ⟨ha_mem, Finset.mem_product.mpr ⟨he_mem, hw_mem⟩⟩⟩
        let j : Fin Cert.card := equivC ⟨cert, hcert_mem⟩
        have hj_lt : j.val < Cert.card := j.isLt
        let i : Fin M := ⟨j.val + 2, by change j.val + 2 < 2 + Cert.card; omega⟩
        have hi_val : i.val = j.val + 2 := rfl
        have hi0 : i.val ≠ 0 := by omega
        have hi1 : i.val ≠ 1 := by omega
        have hj_eq : (⟨i.val - 2, by omega⟩ : Fin Cert.card) = j :=
          Fin.ext (by change i.val - 2 = j.val; omega)
        have hc_eq : (equivC.symm ⟨i.val - 2, by omega⟩).1 = cert := by
          rw [hj_eq]
          exact congrArg Subtype.val (equivC.symm_apply_apply ⟨cert, hcert_mem⟩)
        refine ⟨i, ?_, ?_⟩
        · dsimp [L]
          rw [dite_eq_right hi0, dite_eq_right hi1]
          refine ⟨hXt, ?_, ?_, ?_⟩ <;> simp [hc_eq, cert]
        · dsimp [R]
          rw [dite_eq_right hi0, dite_eq_right hi1]
          simp only [hc_eq, cert]
          refine ⟨hYt, ?_⟩
          have hexact := hhist_exact h X Y hXt hSY hh_inj
          dsimp only [NE, degX] at hexact hprice_def hb_lt ⊢
          omega
  · rintro ⟨i, hiL, hiR⟩
    by_cases hi0 : i.val = 0
    · dsimp [L] at hiL
      rw [dite_eq_left hi0] at hiL
      have hcard_big : t < (X ∪ Y).card := by
        rw [Finset.card_union_of_disjoint hXY]
        omega
      exact price_gt_of_card_gt N Δ s b hb G hΔ (X ∪ Y) hcard_big
    · by_cases hi1 : i.val = 1
      · dsimp [R] at hiR
        rw [dite_eq_right hi0, dite_eq_left hi1] at hiR
        have hcard_big : t < (X ∪ Y).card := by
          rw [Finset.card_union_of_disjoint hXY]
          omega
        exact price_gt_of_card_gt N Δ s b hb G hΔ (X ∪ Y) hcard_big
      · dsimp [L] at hiL
        dsimp [R] at hiR
        rw [dite_eq_right hi0, dite_eq_right hi1] at hiL hiR
        rcases hiL with ⟨hXt, ha_eq, he_eq, hw_eq⟩
        rcases hiR with ⟨_, hlt⟩
        rw [← ha_eq, ← he_eq, ← hw_eq] at hlt
        have hsound := hhist_sound (equivC.symm ⟨i.val - 2, by omega⟩).1.1 X Y hXt hSY
        dsimp only [NE, degX] at hsound hlt hprice_def ⊢
        omega

end PEqualNP.Outside.L_pcx_662

theorem PEqualNP.Outside.L_pcx_662 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ N Δ s b : ℕ, b ≤ s*(s+1)/2 →
  ∀ G : Finset (Finset (Fin N)), (∀ e ∈ G, e.card = 2) →
    (∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ) →
    let price := fun A : Finset (Fin N) => 1 + A.card +
      (A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)).card
    let m := (Δ+1)*(s+Δ+1)
    ∀ S : Finset (Fin N), ∃ M : ℕ,
      M ≤ 2 + 2^(6*m)*(1 + m*(1 + Nat.log 2 (N+1))) ∧
      ∃ L R : Fin M → Finset (Fin N) → Prop,
        ∀ X Y : Finset (Fin N), X ⊆ S → Disjoint S Y →
          (b < price (X ∪ Y) ↔ ∃ i, L i X ∧ R i Y)) := by
  intro N Δ s b hb G _ hΔ price m S
  have hΔ' : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v, w} : Finset (Fin N)) ∈ G)).card ≤ Δ := by
    intro v
    convert hΔ v
  rcases PEqualNP.Outside.L_pcx_662.main_core N Δ s b hb G hΔ' S with ⟨M, hM, L, R, hLR⟩
  refine ⟨M, hM, L, R, ?_⟩
  intro X Y hXS hSY
  dsimp only [price]
  convert hLR X Y hXS hSY
