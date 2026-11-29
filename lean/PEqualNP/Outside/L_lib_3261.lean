import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3261_aux

abbrev Arc (n : Nat) := {e : Fin n × Fin n // e.1 ≠ e.2}

def step {n : Nat} (x : Arc n → Bool) (S : Finset (Fin n)) (e : Arc n) :=
  if x e = false ∧ e.val.1 ∈ S then insert e.val.2 S else S

theorem step_inc {n} (x : Arc n → Bool) (S) (e) : S ⊆ step x S e := by
  unfold step
  split <;> simp

theorem step_mono {n} (x : Arc n → Bool) {S U} (h : S ⊆ U) (e) :
    step x S e ⊆ step x U e := by
  unfold step
  split <;> split <;> grind

theorem scan_sub {n} (x : Arc n → Bool) {a b : List (Arc n)} (h : a.Sublist b)
    {S U} (hSU : S ⊆ U) : a.foldl (step x) S ⊆ b.foldl (step x) U := by
  induction h generalizing S U with
  | slnil => exact hSU
  | cons e h ih => exact ih (hSU.trans (step_inc x U e))
  | cons_cons e h ih => exact ih (step_mono x hSU e)

theorem shorten {n} (x : Arc n → Bool) (l : List (Arc n)) (S) :
    ∃ w : List (Arc n), w.Nodup ∧ w.length ≤ l.length ∧
      (∀ e ∈ w, e.val.2 ∉ S) ∧ w.foldl (step x) S = l.foldl (step x) S := by
  induction l generalizing S with
  | nil => exact ⟨[], by simp⟩
  | cons e l ih =>
    by_cases he : step x S e = S
    · obtain ⟨w, hn, hl, hm, hw⟩ := ih S
      exact ⟨w, hn, by simp; omega, hm, by simpa [he] using hw⟩
    · obtain ⟨w, hn, hl, hm, hw⟩ := ih (step x S e)
      have hcond : x e = false ∧ e.val.1 ∈ S := by
        by_contra hc
        exact he (by simp [step, hc])
      have hv : e.val.2 ∉ S := by
        intro hv
        exact he (by simp [step, hcond, hv])
      have hv' : e.val.2 ∈ step x S e := by simp [step, hcond]
      refine ⟨e :: w, List.nodup_cons.mpr ⟨fun hh => hm e hh hv', hn⟩,
        by simpa using hl, ?_, hw⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hh
      · exact hv
      · exact fun hs => hm f hh (step_inc x S e hs)

def arcRel {n} (x : Arc n → Bool) (a b : Fin n) :=
  ∃ e : Arc n, e.val = (a,b) ∧ x e = false

theorem safeScan {n} (x : Arc n → Bool) (s : Fin n) (l : List (Arc n)) (S)
    (hs : ∀ v ∈ S, Relation.ReflTransGen (arcRel x) s v) :
    ∀ v ∈ l.foldl (step x) S, Relation.ReflTransGen (arcRel x) s v := by
  induction l generalizing S with
  | nil => exact hs
  | cons e l ih =>
    apply ih
    intro v hv
    unfold step at hv
    split at hv
    next hc =>
      rcases Finset.mem_insert.mp hv with rfl | hh
      · exact (hs _ hc.2).tail ⟨e, rfl, hc.1⟩
      · exact hs _ hh
    next => exact hs _ hv

theorem pathList {n} (x : Arc n → Bool) (j : Nat) (p : Fin (j+1) → Fin n)
    (hp : ∀ v : Fin j, arcRel x (p v.castSucc) (p v.succ)) :
    ∃ w : List (Arc n), w.length = j ∧ p (Fin.last j) ∈ w.foldl (step x) {p 0} := by
  induction j with
  | zero => exact ⟨[], by simp⟩
  | succ j ih =>
    obtain ⟨w, hl, hw⟩ := ih (fun i => p i.castSucc) (fun i => hp i.castSucc)
    obtain ⟨e, he, hx⟩ := hp (Fin.last j)
    have hfirst := congrArg Prod.fst he
    have hlast := congrArg Prod.snd he
    refine ⟨w ++ [e], by simp [hl], ?_⟩
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsrc : e.val.1 ∈ w.foldl (step x) {p 0} := by rwa [hfirst]
    simp [step, hx, hsrc, hlast, Fin.succ_last]

theorem combine {n h} (x : Arc n → Bool) (s : Fin n) (r : Nat) (pin : Fin r → Fin n)
    (hp : ∀ i, ∃ j ≤ h, ∃ p : Fin (j+1) → Fin n, p 0 = s ∧ p (Fin.last j) = pin i ∧
       ∀ v : Fin j, arcRel x (p v.castSucc) (p v.succ)) :
    ∃ w : List (Arc n), w.length ≤ r*h ∧ ∀ i, pin i ∈ w.foldl (step x) {s} := by
  induction r with
  | zero => exact ⟨[], by simp, fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨w, hl, hw⟩ := ih (fun i => pin i.castSucc) (fun i => hp i.castSucc)
    obtain ⟨j, hj, p, h0, hlast, hwalk⟩ := hp (Fin.last r)
    obtain ⟨u, hu, hend⟩ := pathList x j p hwalk
    rw [h0, hlast] at hend
    refine ⟨w ++ u, by simp [Nat.succ_mul, hu]; omega, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact scan_sub x (List.sublist_append_right w u) (fun _ hz => hz) hend
    · exact scan_sub x (List.sublist_append_left w u) (fun _ hz => hz) (hw k)

theorem map_perm_of_nodup {α : Type} {v w : List α} (hp : v.Perm w) (hw : w.Nodup) :
    ∃ τ : Equiv.Perm α, v.map τ = w := by
  classical
  have hv := hw.perm hp.symm
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair v.get
    (fun i => w.get (Fin.cast hp.length_eq i)) (List.nodup_iff_injective_get.mp hv)
    ((List.nodup_iff_injective_get.mp hw).comp (Fin.cast_injective _))
  refine ⟨τ, List.ext_getElem (by simpa using hp.length_eq) ?_⟩
  intro i hi hj
  rw [List.getElem_map]
  exact hτ ⟨i, by simpa using hi⟩

noncomputable def ordering {α : Type} [Fintype α] (σ : Equiv.Perm α) : List α :=
  (Finset.univ : Finset α).toList.map σ

theorem ordering_valid {α : Type} [Fintype α] (σ : Equiv.Perm α) :
    (ordering σ).Nodup ∧ ∀ a, a ∈ ordering σ := by
  classical
  refine ⟨(Finset.nodup_toList _).map σ.injective, fun a => ?_⟩
  exact List.mem_map.mpr ⟨σ.symm a, by simp, by simp⟩

theorem order_count {α : Type} [Fintype α] [DecidableEq α] (w : List α) (hw : w.Nodup)
    :
    Fintype.card (Equiv.Perm α) ≤ w.length.factorial *
      (Finset.univ.filter (fun σ : Equiv.Perm α => w.Sublist (ordering σ))).card := by
  classical
  let G := fun v : List α => Finset.univ.filter (fun σ : Equiv.Perm α => v.Sublist (ordering σ))
  let P := w.permutations.toFinset
  have hcov : Finset.univ ⊆ P.biUnion G := by
    intro σ _
    let v := (ordering σ).filter (fun a => decide (a ∈ w))
    have hperm : v.Perm w := by
      refine (List.perm_ext_iff_of_nodup (List.Nodup.filter _ (ordering_valid σ).1) hw).mpr ?_
      intro a
      simp [(ordering_valid σ).2]
    exact Finset.mem_biUnion.mpr ⟨v, by simpa [P, List.mem_permutations] using hperm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.filter_sublist⟩⟩
  have hsize (v) (hv : v ∈ P) : (G v).card ≤ (G w).card := by
    have hp : v.Perm w := by simpa [P, List.mem_permutations] using hv
    obtain ⟨τ, ht⟩ := map_perm_of_nodup hp hw
    apply Finset.card_le_card_of_injOn (fun σ => σ.trans τ)
    · intro σ hσ
      have hs := (Finset.mem_filter.mp hσ).2.map τ
      rw [ht] at hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ordering, List.map_map] using hs⟩
    · intro σ _ ρ _ he
      ext a
      exact τ.injective (DFunLike.congr_fun he a)
  have hP : P.card ≤ w.length.factorial := by
    simpa [P, List.length_permutations] using w.permutations.toFinset_card_le
  calc
    Fintype.card (Equiv.Perm α) = (Finset.univ : Finset (Equiv.Perm α)).card := by simp
    _ ≤ (P.biUnion G).card := Finset.card_le_card hcov
    _ ≤ ∑ v ∈ P, (G v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ P, (G w).card := Finset.sum_le_sum hsize
    _ = P.card * (G w).card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hP

open scoped BigOperators

theorem sample_menu {A C : Type} [Fintype A] [Nonempty A] [Fintype C]
    (R : C → A → Prop) [∀ c a, Decidable (R c a)] (T m : Nat) (hT : 0 < T)
    (hgood : ∀ c, Fintype.card A ≤ T * (Finset.univ.filter (R c)).card)
    (hconstraints : (Fintype.card C : ℝ) ≤ Real.exp ((m : ℝ) / (8 * T))) :
    ∃ f : Fin m → A, ∀ c, m ≤ 2*T*(Finset.univ.filter (fun i => R c (f i))).card := by
  classical
  let wt (c : C) (a : A) : ℝ := if R c a then Real.exp (-1) else 1
  let K : ℝ := Fintype.card A
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hw (c : C) (a : A) : 0 ≤ wt c a := by unfold wt; split <;> positivity
  have he : Real.exp (-1) ≤ 3/8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have he' := Real.exp_one_gt_d9
    norm_num at *
    linarith
  have havg (c : C) : ∑ a, wt c a ≤ K * Real.exp (-5 / (8 * T)) := by
    let g := (Finset.univ.filter (R c)).card
    let b := (Finset.univ.filter (fun a => ¬R c a)).card
    have hsum : (g : ℝ) + b = K := by
      dsimp [K, g, b]
      exact_mod_cast (Finset.univ.card_filter_add_card_filter_not (R c))
    have hfrac : K ≤ T * (g : ℝ) := by dsimp [K, g]; exact_mod_cast hgood c
    calc
      ∑ a, wt c a = (g : ℝ) * Real.exp (-1) + b := by simp [wt, Finset.sum_ite, g, b]
      _ ≤ (g : ℝ) * (3/8) + b := by gcongr
      _ ≤ K * (-5 / (8 * T) + 1) := by
        field_simp
        nlinarith [hsum, hfrac, mul_le_mul_of_nonneg_right (le_of_eq hsum) ht.le,
          mul_le_mul_of_nonneg_right (le_of_eq hsum.symm) ht.le]
      _ ≤ K * Real.exp (-5 / (8 * T)) := by
        exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hk
  let score (f : Fin m → A) (c : C) := ∏ i, wt c (f i)
  have hprod (c : C) : ∑ f, score f c = (∑ a, wt c a)^m := by
    have hf := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset A))
      (fun _ a => wt c a)
    simpa [score] using hf.symm
  have htotal : ∑ f : Fin m → A, ∑ c, score f c ≤
      ∑ _f : Fin m → A, Real.exp (-(m : ℝ)/(2*T)) := by
    rw [Finset.sum_comm]
    calc
      ∑ c, ∑ f, score f c ≤ ∑ _c : C, (K * Real.exp (-5 / (8 * T))) ^ m := by
        apply Finset.sum_le_sum
        intro c _
        rw [hprod]
        exact pow_le_pow_left₀ (Finset.sum_nonneg (fun a _ => hw c a)) (havg c) _
      _ = K^m * ((Fintype.card C : ℝ) * Real.exp (m * (-5 / (8 * T)))) := by
        simp [mul_pow, Real.exp_nat_mul]
        ring
      _ ≤ K^m * (Real.exp ((m : ℝ)/(8*T)) * Real.exp (m * (-5 / (8 * T)))) := by
        gcongr
      _ = ∑ _f : Fin m → A, Real.exp (-(m : ℝ)/(2*T)) := by
        rw [← Real.exp_add]
        have hx : (m : ℝ)/(8*T) + m * (-5/(8*T)) = -m/(2*T) := by ring
        simp [hx, K]
  obtain ⟨f, _, hf⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htotal
  refine ⟨f, fun c => ?_⟩
  let k := (Finset.univ.filter (fun i => R c (f i))).card
  have hs : score f c ≤ Real.exp (-(m : ℝ)/(2*T)) :=
    (Finset.single_le_sum (fun c' _ => Finset.prod_nonneg (fun i _ => hw c' (f i)))
      (Finset.mem_univ c)).trans hf
  have hs' : score f c = Real.exp (-(k : ℝ)) := by
    simp [score, wt, Finset.prod_ite, k, ← Real.exp_nat_mul]
  rw [hs', Real.exp_le_exp] at hs
  have hh : (m : ℝ) ≤ 2 * T * k := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 2*T)).mp hs
    linarith
  exact_mod_cast hh

def decode {α : Type} [DecidableEq α] {L : Nat} (c : Fin L → Option α) :=
  ((List.ofFn c).filterMap id).dedup

theorem decode_surj {α : Type} [DecidableEq α] {L : Nat} (w : List α) (hn : w.Nodup)
    (hl : w.length ≤ L) : ∃ c : Fin L → Option α, decode c = w := by
  let v := w.map some ++ List.replicate (L-w.length) none
  have hv : v.length = L := by simp [v]; omega
  let c := fun i : Fin L => v.get (Fin.cast hv.symm i)
  have hc : List.ofFn c = v := by
    apply List.ext_getElem (by simpa using hv.symm)
    intro i hi hj
    simp [c]
  refine ⟨c, ?_⟩
  simp [decode, hc, v, List.filterMap_map, hn.dedup]

theorem menu {n L : Nat} :
    ∃ (bits : Nat) (ord : Fin (2^bits) → List (Arc n)),
      2^bits ≤ 64*L.factorial*(L+1)*(1+Nat.log2 (n+1)) ∧
      (∀ z, (ord z).Nodup ∧ ∀ e, e ∈ ord z) ∧
      ∀ w : List (Arc n), w.Nodup → w.length ≤ L →
        2^bits ≤ 2*L.factorial*(Finset.univ.filter (fun z => w.Sublist (ord z))).card := by
  classical
  let T := L.factorial
  let k := 1 + Nat.log2 (n+1)
  let B := 64*T*(L+1)*k
  let m := 2^B.log2
  let C := Fin L → Option (Arc n)
  let A := Equiv.Perm (Arc n)
  have ht : 0 < T := Nat.factorial_pos _
  have hk : 0 < k := by dsimp [k]; omega
  have hB : 0 < B := by dsimp [B]; positivity
  have hlo : B < 2*m := by
    have hz := (Nat.log2_lt (Nat.ne_of_gt hB)).mp (Nat.lt_succ_self B.log2)
    simpa [m, pow_succ, Nat.mul_comm] using hz
  have hn2 : n+1 ≤ 2^k := by
    have hz := (Nat.log2_lt (Nat.succ_ne_zero n)).mp (Nat.lt_succ_self (n+1).log2)
    exact le_of_lt (by simpa [k, Nat.add_comm] using hz)
  have hcard : Fintype.card (Arc n) ≤ n*n := by
    exact (Fintype.card_subtype_le _).trans_eq (by simp)
  have hcc : Fintype.card C ≤ 2^(2*k*L) := by
    have hc : Fintype.card (Option (Arc n)) ≤ (n+1)^2 := by
      rw [Fintype.card_option]
      nlinarith
    calc
      Fintype.card C = (Fintype.card (Option (Arc n))) ^ L := by simp [C]
      _ ≤ ((2^k)^2)^L := Nat.pow_le_pow_left (hc.trans (Nat.pow_le_pow_left hn2 _)) _
      _ = _ := by rw [← pow_mul, ← pow_mul]; ring_nf
  have hbound : (Fintype.card C : ℝ) ≤ Real.exp ((m:ℝ)/(8*T)) := by
    calc
      (Fintype.card C : ℝ) ≤ (2:ℝ)^(2*k*L) := by exact_mod_cast hcc
      _ ≤ Real.exp 1 ^ (2*k*L) := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp, le_div_iff₀ (by positivity)]
        push_cast
        have hnat : 2*k*L*(8*T) ≤ m := by
          dsimp [B] at hlo
          nlinarith [Nat.zero_le (T*k), Nat.zero_le (T*k*L)]
        exact_mod_cast (by simpa using hnat : 2*k*L*1*(8*T) ≤ m)
  let R := fun (c : C) (a : A) => (decode c).Sublist (ordering a)
  have hgood (c : C) : Fintype.card A ≤ T * (Finset.univ.filter (R c)).card := by
    have hc : (decode c).length ≤ L := by
      apply (List.dedup_sublist _).length_le.trans
      simpa using List.length_filterMap_le id (List.ofFn c)
    exact (order_count (decode c) (List.nodup_dedup _)).trans
      (Nat.mul_le_mul_right _ (Nat.factorial_le hc))
  obtain ⟨f, hf⟩ := sample_menu R T m ht hgood hbound
  refine ⟨B.log2, fun z => ordering (f z), Nat.log2_self_le hB.ne',
    fun z => ordering_valid (f z), ?_⟩
  intro w hn hl
  obtain ⟨c, hc⟩ := decode_surj w hn hl
  simpa [R, hc] using hf c

theorem padding {m T : Nat} (hT : 0 < T) (F : Fin m → Prop) [DecidablePred F]
    (P : Prop) [Decidable P] (sound : ∀ i, F i → P)
    (freq : P → m ≤ 2*T*(Finset.univ.filter F).card) :
    let D := 2^(4+Nat.log2 T)
    (D+2)*(m*D) ≤ 2*D*((Finset.univ : Finset (Fin m × Fin D)).filter
      (fun z => (decide (F z.1) || decide (z.2.val < D/2-1)) = decide P)).card := by
  classical
  intro D
  let q := 8*2^T.log2
  have hd : D = 2*q := by dsimp [D, q]; rw [pow_add]; ring
  have hq : 4*T ≤ q := by
    have hz := (Nat.log2_lt hT.ne').mp (Nat.lt_succ_self T.log2)
    rw [pow_succ] at hz
    dsimp [q]
    omega
  have hqpos : 0 < q := by omega
  have hhalf : D/2 = q := by omega
  let low := Finset.univ.filter (fun j : Fin D => j.val < D/2-1)
  let high := Finset.univ.filter (fun j : Fin D => ¬ j.val < D/2-1)
  let good := Finset.univ.filter F
  have hlow : low.card = q-1 := by
    let cut : Fin D := ⟨q-1, by omega⟩
    have hset : low = Finset.Iio cut := by ext v; simp [low, cut, hhalf, Fin.lt_def]
    rw [hset, Fin.card_Iio]
  have hhigh : high.card = q+1 := by
    have hz := Finset.univ.card_filter_add_card_filter_not (fun j : Fin D => j.val < D/2-1)
    change low.card + high.card = _ at hz
    rw [Finset.card_fin, hlow] at hz
    omega
  let U : Finset (Fin m) := Finset.univ
  have hu : U.card = m := Finset.card_fin _
  by_cases hp : P
  · have hset : (Finset.univ.filter (fun z : Fin m × Fin D =>
          (decide (F z.1) || decide (z.2.val < D/2-1)) = decide P)) =
        (U ×ˢ low) ∪ (good ×ˢ high) := by
      ext z
      simp [U, good, low, high, hp]
      by_cases hf : F z.1 <;> simp [hf]
      omega
    have hdis : Disjoint (U ×ˢ low) (good ×ˢ high) := by
      rw [Finset.disjoint_left]
      intro z ha hb
      exact (Finset.mem_filter.mp (Finset.mem_product.mp hb).2).2
        ((Finset.mem_filter.mp (Finset.mem_product.mp ha).2).2)
    rw [hset, Finset.card_union_of_disjoint hdis, Finset.card_product, Finset.card_product,
      hu, hlow, hhigh]
    have hneed : 2*m ≤ good.card*(q+1) := by
      have h := freq hp
      change m ≤ 2*T*good.card at h
      nlinarith [Nat.mul_le_mul_left good.card hq]
    have hqm : m*(q-1) + m = m*q := by rw [← Nat.mul_succ]; congr 1; omega
    have hbase : m*(q+1) ≤ m*(q-1) + good.card*(q+1) := by nlinarith
    calc
      (D+2)*(m*D) = 2*D*(m*(q+1)) := by rw [hd]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hbase
  · have hnone (i : Fin m) : ¬F i := fun hh => hp (sound i hh)
    have hset : (Finset.univ.filter (fun z : Fin m × Fin D =>
          (decide (F z.1) || decide (z.2.val < D/2-1)) = decide P)) = U ×ˢ high := by
      ext z
      simp [U, high, hp, hnone]
    rw [hset, Finset.card_product, hu, hhigh, hd]
    apply le_of_eq
    ring

end PEqualNP.Outside.L_lib_3261_aux

open PEqualNP.Outside.L_lib_3261_aux

theorem PEqualNP.Outside.L_lib_3261 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h r : Nat), 3 ≤ n → 0 < h → 0 < r →
  let V := Fin n
  let E := {e : V × V // e.1 ≠ e.2}
  let edge := fun (x : E → Bool) (a b : V) => ∃ e : E, e.val = (a,b) ∧ x e = false
  let visit := fun (order : List E) (x : E → Bool) (s : V) =>
    order.foldl (fun (seen : Finset V) e =>
      if x e = false ∧ e.val.1 ∈ seen then insert e.val.2 seen else seen) {s}
  let valid := fun (order : List E) => order.Nodup ∧ ∀ e : E, e ∈ order
  let L := r*h
  let T := L.factorial
  let D := 2^(4+Nat.log2 T)
  ∃ (bits : Nat) (order : Fin (2^bits) → List E),
    2^bits ≤ 64*T*(L+1)*(1+Nat.log2 (n+1)) ∧ (∀ z, valid (order z)) ∧
    ∀ (x : E → Bool) (s : V) (pin : Fin r → V),
      let actual := ∀ i, Relation.ReflTransGen (edge x) s (pin i)
      let short := ∀ i, ∃ j : Nat, j ≤ h ∧ ∃ path : Fin (j+1) → V,
        path 0 = s ∧ path (Fin.last j) = pin i ∧
        ∀ v : Fin j, edge x (path v.castSucc) (path v.succ)
      let found := fun z => ∀ i, pin i ∈ visit (order z) x s
      (∀ z, found z → actual) ∧
      (short → 2^bits ≤ 2*T*((Finset.univ : Finset (Fin (2^bits))).filter found).card) ∧
      ((actual → short) →
        (D+2)*(2^bits*D) ≤ 2*D*((Finset.univ : Finset (Fin (2^bits) × Fin D)).filter
          (fun z => (decide (found z.1) || decide (z.2.val < D/2-1)) = decide actual)).card)) := by
  classical
  intro n h r hn hh hr V E edge visit valid L T D
  obtain ⟨bits, ord, hbound, hvalid, hcover⟩ := menu (n := n) (L := L)
  refine ⟨bits, ord, hbound, hvalid, ?_⟩
  intro x s pin actual short found
  let : ∀ P : Prop, Decidable P := Classical.propDecidable
  have visit_eq (l : List E) : visit l x s = l.foldl (step x) {s} := by
    unfold visit step
    congr 1
    funext S e
    by_cases he : x e = false ∧ e.val.1 ∈ S <;> simp [he]
    ext v
    simp
  have hsound (z) (hz : found z) : actual := by
    intro i
    have hv := hz i
    rw [visit_eq] at hv
    exact safeScan x s (ord z) {s} (by intro v hv'; simp at hv'; subst v; exact .refl) _ hv
  have hfreq (hs : short) : 2^bits ≤ 2*T*(Finset.univ.filter found).card := by
    obtain ⟨u, hu, hpin⟩ := combine x s r pin hs
    obtain ⟨w, hnw, hlw, _, heq⟩ := shorten x u {s}
    have hc := hcover w hnw (hlw.trans hu)
    apply hc.trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    rw [visit_eq]
    have hsubl : w.Sublist (ord z) := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hz
    apply scan_sub x hsubl (fun _ hv => hv)
    rw [heq]
    exact hpin i
  refine ⟨hsound, hfreq, fun hp => ?_⟩
  convert padding (Nat.factorial_pos L) found actual hsound (fun hact => hfreq (hp hact)) using 1
  congr!
