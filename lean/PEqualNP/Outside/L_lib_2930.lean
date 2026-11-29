import Mathlib

namespace PEqualNP.Outside.L_lib_2930_aux

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Literal (n : ℕ) := Fin n × Bool

def full {n} (w : Word n) : Finset (Literal n) := Finset.univ.filter (fun v => w v.1 = v.2)

def submod {n} (f : Finset (Literal n) → ℕ) : Prop :=
  ∀ X Y, f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y

theorem split_bound {n b} {f : Finset (Literal n) → ℕ} (hf : submod f)
    (conflict : ∀ S i s, (i,s) ∈ S → (i,!s) ∈ S → b < f S)
    (B : Finset (Word n)) (ne : B.Nonempty) (cheap : ∀ w ∈ B, f (full w) ≤ b) :
    ∃ S, (∀ i s, (∀ w ∈ B, w i = s) → (i,s) ∈ S) ∧ f S + B.card ≤ b+1 := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    obtain ⟨u,hu⟩ := ne
    by_cases same : ∀ w ∈ B, w = u
    · have eq : B = {u} := Finset.ext fun w => by
        simp only [Finset.mem_singleton]
        exact ⟨same w, fun h => h ▸ hu⟩
      refine ⟨full u, fun i s h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h u hu⟩, ?_⟩
      simpa [eq] using Nat.add_le_add_right (cheap u hu) 1
    · push Not at same
      obtain ⟨v,hv,hdiff⟩ := same
      obtain ⟨i,hi⟩ : ∃ i, v i ≠ u i := by
        by_contra! h
        exact hdiff (funext h)
      let P (w : Word n) := w i = u i
      let L := B.filter P
      let R := B.filter (fun w => ¬ P w)
      have left := ih L (Finset.filter_ssubset.mpr ⟨v,hv,hi⟩)
        ⟨u, Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
        (fun w h => cheap w (Finset.mem_filter.mp h).1)
      have right := ih R (Finset.filter_ssubset.mpr ⟨u,hu,fun h => h rfl⟩)
        ⟨v, Finset.mem_filter.mpr ⟨hv,hi⟩⟩
        (fun w h => cheap w (Finset.mem_filter.mp h).1)
      obtain ⟨X,hX,cX⟩ := left
      obtain ⟨Y,hY,cY⟩ := right
      have hx : (i,u i) ∈ X := hX _ _ fun w hw => (Finset.mem_filter.mp hw).2
      have hy : (i, !(u i)) ∈ Y := by
        apply hY
        intro w hw
        have h : w i ≠ u i := (Finset.mem_filter.mp hw).2
        cases h₁ : w i <;> cases h₂ : u i <;> simp_all
      have costly := conflict (X ∪ Y) i (u i) (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy)
      have hsub := hf X Y
      have counts : L.card + R.card = B.card := Finset.card_filter_add_card_filter_not P
      refine ⟨X ∩ Y, fun j s h => Finset.mem_inter.mpr ⟨hX j s (fun w hw =>
        h w (Finset.mem_filter.mp hw).1), hY j s (fun w hw => h w (Finset.mem_filter.mp hw).1)⟩, ?_⟩
      omega


abbrev Vert {n : ℕ} (d : Fin n → ℕ) := (i : Fin n) × Fin (d i + 2)
abbrev Wide {n : ℕ} (d : Fin n → ℕ) := {i : Fin n // 0 < d i}
abbrev Narrow {n : ℕ} (d : Fin n → ℕ) := {i : Fin n // ¬ 0 < d i}

def graph {n} {d : Fin n → ℕ} (w : ∀ i, Fin (d i + 2)) : Finset (Vert d) :=
  Finset.univ.image fun i => Sigma.mk i (w i)

def emb {n} {d : Fin n → ℕ} (e : ∀ i, Bool ↪ Fin (d i + 2)) : Literal n ↪ Vert d where
  toFun v := ⟨v.1, e v.1 v.2⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain rfl := congrArg Sigma.fst h
    exact congrArg (Prod.mk i) ((e i).injective (Sigma.mk.inj_iff.mp h).2.eq)

theorem map_full {n} {d : Fin n → ℕ} (e : ∀ i, Bool ↪ Fin (d i + 2)) (w : Word n) :
    (full w).map (emb e) = graph (fun i => e i (w i)) := by
  ext v
  simp only [Finset.mem_map, full, Finset.mem_filter, Finset.mem_univ, true_and,
    graph, Finset.mem_image]
  constructor
  · rintro ⟨⟨i,x⟩,h,rfl⟩
    exact ⟨i, by rw [h]; rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨(i,w i), rfl, rfl⟩

theorem box_exact {n k} {d : Fin n → ℕ} (b : Fin k → ℕ)
    (F : Fin k → Finset (Vert d) → ℕ)
    (sm : ∀ j X Y, F j (X ∩ Y) + F j (X ∪ Y) ≤ F j X + F j Y)
    (recog : ∀ S, (∃ j, F j S ≤ b j) ↔ ∃ w : ∀ i, Fin (d i + 2), ∀ v ∈ S, w v.1 = v.2)
    (total : ∑ j, (b j + 1) = 2^n) (e : ∀ i, Bool ↪ Fin (d i + 2)) (j : Fin k) :
    (∑ w : Word n, if F j (graph (fun i => e i (w i))) ≤ b j then 1 else 0) = b j + 1 := by
  classical
  let B (l : Fin k) := Finset.univ.filter (fun w : Word n => F l (graph (fun i => e i (w i))) ≤ b l)
  have bound (l : Fin k) : (B l).card ≤ b l + 1 := by
    rcases (B l).eq_empty_or_nonempty with he | hn
    · simp [he]
    let f := fun S : Finset (Literal n) => F l (S.map (emb e))
    have hs : submod f := by
      intro X Y
      simpa [f, Finset.map_inter, Finset.map_union] using sm l (X.map (emb e)) (Y.map (emb e))
    have hc (S : Finset (Literal n)) (i : Fin n) (x : Bool) (hx : (i,x) ∈ S)
        (hy : (i,!x) ∈ S) : b l < f S := by
      by_contra! small
      obtain ⟨w,hw⟩ := (recog _).1 ⟨l,small⟩
      have h₁ : w i = e i x := hw _ (Finset.mem_map_of_mem (emb e) hx)
      have h₂ : w i = e i (!x) := hw _ (Finset.mem_map_of_mem (emb e) hy)
      have h := h₁.symm.trans h₂
      have hh := (e i).injective h
      cases x <;> contradiction
    obtain ⟨S,_,h⟩ := split_bound hs hc (B l) hn (by
      intro w hw
      simpa [f, map_full] using (Finset.mem_filter.mp hw).2)
    omega
  have cover : (Finset.univ : Finset (Word n)) ⊆ Finset.univ.biUnion B := by
    intro w _
    have fit (v : Vert d) (hv : v ∈ graph (fun i => e i (w i))) : e v.1 (w v.1) = v.2 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      rfl
    obtain ⟨l,hl⟩ := (recog _).2 ⟨fun i => e i (w i),fit⟩
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
  have lower := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have eq : (∑ l, (B l).card) = ∑ l, (b l+1) := by
    apply le_antisymm (Finset.sum_le_sum fun l _ => bound l)
    simpa [Word, total] using lower
  have hj : (B j).card = b j + 1 := by
    by_contra! h
    have lt := Finset.sum_lt_sum (s := Finset.univ) (f := fun l => (B l).card)
      (g := fun l => b l + 1) (fun l _ => bound l) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (bound j) h⟩
    omega
  simpa [B, Finset.sum_boole] using hj


def bitVal (x : Bool) : Fin 3 := if x then 1 else 0

def smallLetter {a : ℕ} (x : Bool) : Fin (a+2) :=
  ⟨x.toNat, by cases x <;> simp⟩

def paint {n} {d : Fin n → ℕ} (t : Wide d → Fin 3) (u : Narrow d → Bool)
    (i : Fin n) : Fin (d i + 2) :=
  if h : 0 < d i then (t ⟨i,h⟩).castLE (by omega) else smallLetter (u ⟨i,h⟩)

def letterBox {n} {d : Fin n → ℕ} (t : Wide d → Fin 3) (i : Fin n) : Bool ↪ Fin (d i + 2) where
  toFun x := if h : 0 < d i then (t ⟨i,h⟩ + bitVal x).castLE (by omega) else smallLetter x
  inj' := by
    intro x y he
    split at he
    · rename_i h
      have hb := add_left_cancel ((Fin.castLE_injective _) he)
      cases x <;> cases y <;> simp_all [bitVal]
    · rename_i h
      have hh := congrArg Fin.val he
      cases x <;> cases y <;> simp_all [smallLetter]

theorem count_dvd {n} {d : Fin n → ℕ} (f : ((i : Fin n) → Fin (d i + 2)) → ℕ) (C : ℕ)
    (hbox : ∀ t : Wide d → Fin 3, (∑ w : Word n, f (fun i => letterBox t i (w i))) = C) :
    2^(Fintype.card (Wide d)) ∣ C := by
  classical
  let val (u : Narrow d → Bool) := ∑ t : Wide d → Fin 3, f (paint t u)
  have inner (w : Word n) : (∑ t : Wide d → Fin 3, f (fun i => letterBox t i (w i))) =
      val (fun i => w i.val) := by
    let a : Wide d → Fin 3 := fun i => bitVal (w i.val)
    have eq (t : Wide d → Fin 3) : (fun i => letterBox t i (w i)) =
        paint ((Equiv.addRight a) t) (fun i => w i.val) := by
      funext i
      by_cases h : 0 < d i <;> simp [letterBox, paint, h, a, Equiv.addRight]
    simp_rw [eq]
    exact Equiv.sum_comp (Equiv.addRight a) (fun t => f (paint t (fun i => w i.val)))
  let e := Equiv.piEquivPiSubtypeProd (fun i => 0 < d i) (fun _ => Bool)
  have eq : 3^(Fintype.card (Wide d)) * C =
      2^(Fintype.card (Wide d)) * ∑ u, val u := calc
    _ = ∑ _t : Wide d → Fin 3, C := by simp
    _ = ∑ t : Wide d → Fin 3, ∑ w : Word n, f (fun i => letterBox t i (w i)) := by simp_rw [hbox]
    _ = ∑ w : Word n, val (fun i => w i.val) := by rw [Finset.sum_comm]; simp_rw [inner]
    _ = ∑ p : (Wide d → Bool) × (Narrow d → Bool), val p.2 :=
      e.sum_comp (fun p => val p.2)
    _ = _ := by simp [Fintype.sum_prod_type]
  exact (Nat.coprime_pow_primes _ _ Nat.prime_two Nat.prime_three (by decide)).dvd_of_dvd_mul_left
    ⟨_,eq⟩


def Law {α : Type} [DecidableEq α] (g : Finset α → ℕ) : Prop :=
  (∀ X Y, X ⊆ Y → g Y ≤ g X) ∧ ∀ X Y, g X + g Y ≤ g (X ∩ Y) + g (X ∪ Y)

theorem law_atom {α : Type} [DecidableEq α] (c : ℕ) (p : α → Prop) [DecidablePred p] :
    Law (fun S : Finset α => c - (S.filter p).card) := by
  have mono {X Y : Finset α} (h : X ⊆ Y) := Finset.card_le_card (Finset.filter_subset_filter p h)
  refine ⟨fun _ _ h => Nat.sub_le_sub_left (mono h) _, ?_⟩
  intro X Y
  have hi : (X ∩ Y).filter p = X.filter p ∩ Y.filter p := by ext z; simp; tauto
  have he := Finset.card_union_add_card_inter (X.filter p) (Y.filter p)
  rw [← Finset.filter_union, ← hi] at he
  have hx := mono (Finset.inter_subset_left (s₁ := X) (s₂ := Y))
  have hy := mono (Finset.inter_subset_right (s₁ := X) (s₂ := Y))
  dsimp only
  omega

theorem law_mul {α : Type} [DecidableEq α] {f g : Finset α → ℕ}
    (hf : Law f) (hg : Law g) : Law (fun S => f S * g S) := by
  refine ⟨fun X Y h => Nat.mul_le_mul (hf.1 X Y h) (hg.1 X Y h), ?_⟩
  intro X Y
  have hfx := hf.1 _ _ (Finset.inter_subset_left (s₁ := X) (s₂ := Y))
  have hfy := hf.1 _ _ (Finset.inter_subset_right (s₁ := X) (s₂ := Y))
  have hgy := hg.1 _ _ (Finset.subset_union_right (s₁ := X) (s₂ := Y))
  have hgx := hg.1 _ _ (Finset.subset_union_left (s₁ := X) (s₂ := Y))
  have hgix := hg.1 _ _ (Finset.inter_subset_left (s₁ := X) (s₂ := Y))
  have hfuy := hf.1 _ _ (Finset.subset_union_right (s₁ := X) (s₂ := Y))
  have hs := hf.2 X Y
  have ht := hg.2 X Y
  have h1 := Nat.mul_le_mul hfy (show g Y - g (X ∪ Y) ≤ g (X ∩ Y) - g X by omega)
  have h2 := Nat.mul_le_mul (show f Y - f (X ∪ Y) ≤ f (X ∩ Y) - f X by omega) hgx
  have a := Nat.sub_add_cancel hfx
  have b := Nat.sub_add_cancel hgix
  have c := Nat.sub_add_cancel hfuy
  have e := Nat.sub_add_cancel hgy
  nlinarith only [h1, h2, congrArg (fun v => v * g X) a,
    congrArg (fun v => f (X ∩ Y) * v) b, congrArg (fun v => v * g (X ∪ Y)) c,
    congrArg (fun v => f Y * v) e]

theorem law_prod {α ι : Type} [DecidableEq α] (s : Finset ι) (f : ι → Finset α → ℕ)
    (h : ∀ i, Law (f i)) : Law (fun S => ∏ i ∈ s, f i S) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Law]
  | @insert i s hi ih => simpa [hi] using law_mul (h i) ih

abbrev Pattern {n} (d : Fin n → ℕ) := (i : Narrow d) → Fin (d i.val + 2)

def base {n} {d : Fin n → ℕ} (u : Pattern d) (i : Fin n) : Fin (d i+2) :=
  if h : 0 < d i then 0 else u ⟨i,h⟩

def cap {n} (d : Fin n → ℕ) (i : Fin n) := if 0 < d i then 2 else 1

def marked {n} {d : Fin n → ℕ} (u : Pattern d) (i : Fin n) (v : Vert d) : Prop :=
  v.1 = i ∧ (0 < d i ∨ v.2 ≠ base u v.1)

noncomputable def remain {n} {d : Fin n → ℕ} (u : Pattern d) (i : Fin n) (S : Finset (Vert d)) : ℕ := by
  classical
  exact cap d i - (S.filter (marked u i)).card

noncomputable def weight {n} {d : Fin n → ℕ} (u : Pattern d) (S : Finset (Vert d)) : ℕ :=
  ∏ i, remain u i S

theorem weight_law {n} {d : Fin n → ℕ} (u : Pattern d) : Law (weight u) := by
  classical
  exact law_prod Finset.univ (remain u) fun i => law_atom (cap d i) (marked u i)

theorem weight_bound {n} {d : Fin n → ℕ} (u : Pattern d) (S : Finset (Vert d)) :
    weight u S ≤ 2^(Fintype.card (Wide d)) := calc
  _ ≤ ∏ i, cap d i := Finset.prod_le_prod fun i _ => Nat.sub_le _ _
  _ = _ := by simp [cap, Finset.prod_ite, Wide, Fintype.card_subtype]


theorem weight_sound {n} {d : Fin n → ℕ} (u : Pattern d) (S : Finset (Vert d))
    (h : 0 < weight u S) : ∃ w : ∀ i, Fin (d i+2), ∀ v ∈ S, w v.1 = v.2 := by
  classical
  have pos (i : Fin n) : (S.filter (marked u i)).card < cap d i := by
    have hi := Finset.prod_ne_zero_iff.mp (ne_of_gt h) i (Finset.mem_univ i)
    change cap d i - (S.filter (marked u i)).card ≠ 0 at hi
    omega
  have hx (i : Fin n) : ∃ a : Fin (d i+2), ∀ x, Sigma.mk i x ∈ S → a = x := by
    by_cases wide : 0 < d i
    · by_cases hex : ∃ x, Sigma.mk i x ∈ S
      · obtain ⟨a,ha⟩ := hex
        refine ⟨a, fun x hx => ?_⟩
        have lim : (S.filter (marked u i)).card ≤ 1 := by simpa [cap,wide, Nat.lt_succ_iff] using pos i
        have mem (v : Fin (d i + 2)) (hv : Sigma.mk i v ∈ S) :
            Sigma.mk i v ∈ S.filter (marked u i) := Finset.mem_filter.mpr ⟨hv,rfl,Or.inl wide⟩
        exact (Sigma.mk.inj_iff.mp (Finset.card_le_one.mp lim _ (mem a ha) _ (mem x hx))).2.eq
      · exact ⟨0, fun x hx => (hex ⟨x,hx⟩).elim⟩
    · refine ⟨base u i, fun x hx => ?_⟩
      by_contra hh
      have hm : Sigma.mk i x ∈ S.filter (marked u i) := Finset.mem_filter.mpr ⟨hx,rfl,Or.inr (Ne.symm hh)⟩
      have hp := Finset.card_pos.mpr ⟨_,hm⟩
      have hlt := pos i
      simp only [cap, wide, ↓reduceIte] at hlt
      omega
  choose w hw using hx
  exact ⟨w, fun ⟨i,x⟩ hv => hw i x hv⟩

theorem weight_complete {n} {d : Fin n → ℕ} (w : ∀ i, Fin (d i+2)) (S : Finset (Vert d))
    (h : ∀ v ∈ S, w v.1 = v.2) : 0 < weight (fun i : Narrow d => w i.val) S := by
  classical
  let u : Pattern d := fun i => w i.val
  apply Finset.prod_pos
  intro i _
  change 0 < cap d i - (S.filter (marked u i)).card
  by_cases wide : 0 < d i
  · have lim : (S.filter (marked u i)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      rintro ⟨j,x⟩ hx ⟨l,y⟩ hy
      obtain ⟨hx, hji, _⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hli, _⟩ := Finset.mem_filter.mp hy
      change j = i at hji
      change l = i at hli
      subst j
      subst l
      exact congrArg (Sigma.mk i) ((h _ hx).symm.trans (h _ hy))
    simp [cap,wide]
    omega
  · have he : S.filter (marked u i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨j,x⟩ hv
      obtain ⟨hm,hji,hh⟩ := Finset.mem_filter.mp hv
      change j = i at hji
      subst j
      rcases hh with hw | hw
      · exact wide hw
      · apply hw
        simpa [base,wide,u] using (h _ hm).symm
    simp [he,cap,wide]

theorem pattern_card {n} (d : Fin n → ℕ) :
    Fintype.card (Pattern d) * 2^(Fintype.card (Wide d)) = 2^n := by
  classical
  have count : Fintype.card (Pattern d) = 2^(Fintype.card (Narrow d)) := calc
    _ = ∏ i : Narrow d, (d i.val + 2) := by simp [Pattern, Fintype.card_pi]
    _ = ∏ _i : Narrow d, 2 := Finset.prod_congr rfl (fun i _ => by have := i.property; omega)
    _ = _ := by simp
  rw [count, ← pow_add]
  have hs := Fintype.card_subtype_compl (fun i => 0 < d i)
  have hb := Fintype.card_subtype_le (fun i => 0 < d i)
  simp only [Fintype.card_fin] at hs hb
  congr 1
  change Fintype.card {i : Fin n // ¬ 0 < d i} + Fintype.card {i : Fin n // 0 < d i} = n
  omega


theorem build_bank {n k} {d : Fin n → ℕ} (b : Fin k → ℕ)
    (total : (∑ j, (b j + 1)) = 2^n)
    (divis : ∀ j, 2^(Fintype.card (Wide d)) ∣ (b j + 1)) :
    ∃ F : Fin k → Finset (Vert d) → ℕ,
      (∀ j X Y, F j (X ∩ Y) + F j (X ∪ Y) ≤ F j X + F j Y) ∧
      ∀ S, (∃ j, F j S ≤ b j) ↔ ∃ w : ∀ i, Fin (d i+2), ∀ v ∈ S, w v.1 = v.2 := by
  classical
  let M := 2^(Fintype.card (Wide d))
  choose slots hs using divis
  have mul (j : Fin k) : slots j * M = b j + 1 := by rw [Nat.mul_comm]; exact (hs j).symm
  let Slots := (j : Fin k) × Fin (slots j)
  have size : Fintype.card Slots = Fintype.card (Pattern d) := by
    apply Nat.eq_of_mul_eq_mul_left (n := M) (by dsimp [M]; positivity)
    rw [Nat.mul_comm M, Nat.mul_comm M, pattern_card]
    simpa [Slots, Finset.sum_mul, mul] using total
  let e : Slots ≃ Pattern d := Fintype.equivOfCardEq size
  let D (j : Fin k) (S : Finset (Vert d)) := ∑ t : Fin (slots j), weight (e ⟨j,t⟩) S
  have bd (j : Fin k) (S : Finset (Vert d)) : D j S ≤ b j + 1 := calc
    _ ≤ ∑ _t : Fin (slots j), M := Finset.sum_le_sum fun t _ => weight_bound (e ⟨j,t⟩) S
    _ = _ := by simp [mul]
  refine ⟨fun j S => b j + 1 - D j S, ?_, ?_⟩
  · intro j X Y
    have hs : D j X + D j Y ≤ D j (X ∩ Y) + D j (X ∪ Y) := by
      simp only [D, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ => (weight_law (e ⟨j,t⟩)).2 X Y
    have := bd j X
    have := bd j Y
    have := bd j (X ∩ Y)
    have := bd j (X ∪ Y)
    dsimp only
    omega
  · intro S
    constructor
    · rintro ⟨j,hj⟩
      change b j + 1 - D j S ≤ b j at hj
      have pos : 0 < D j S := by omega
      obtain ⟨t,_,ht⟩ := Finset.sum_pos_iff.mp pos
      exact weight_sound (e ⟨j,t⟩) S ht
    · rintro ⟨w,hw⟩
      let u : Pattern d := fun i => w i.val
      obtain ⟨⟨j,t⟩,he⟩ := e.surjective u
      have hw' : 0 < weight (e ⟨j,t⟩) S := by rw [he]; exact weight_complete w S hw
      have pos : 0 < D j S := Finset.sum_pos_iff.mpr ⟨t,Finset.mem_univ _,hw'⟩
      exact ⟨j, by change b j + 1 - D j S ≤ b j; omega⟩

end PEqualNP.Outside.L_lib_2930_aux

open PEqualNP.Outside.L_lib_2930_aux

theorem PEqualNP.Outside.L_lib_2930 : (∀ n k : Nat, ∀ (extra : Fin n → Nat) (b : Fin k → Nat),
  let V := (i : Fin n) × Fin (extra i + 2)
  let W := (i : Fin n) → Fin (extra i + 2)
  let s := (Finset.univ.filter (fun i : Fin n => 0 < extra i)).card
  (∑ j : Fin k, (b j + 1)) = 2^n →
    ((∃ F : Fin k → Finset V → Nat,
      (∀ j X Y, F j (X ∩ Y) + F j (X ∪ Y) ≤ F j X + F j Y) ∧
      ∀ S : Finset V, (∃ j, F j S ≤ b j) ↔ ∃ w : W, ∀ v ∈ S, w v.1 = v.2) ↔
    ∀ j, 2^s ∣ (b j + 1))) := by
  intro n k d b V W s total
  have hs : Fintype.card (Wide d) = s := Fintype.card_subtype _
  constructor
  · rintro ⟨F,sm,recog⟩ j
    rw [← hs]
    exact count_dvd (d := d) (fun w => if F j (graph w) ≤ b j then 1 else 0) (b j+1)
      (fun t => box_exact b F sm recog total (letterBox t) j)
  · intro h
    exact build_bank b total (fun j => hs ▸ h j)
