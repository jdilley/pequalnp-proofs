import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3272_aux

open Finset Function

noncomputable section

abbrev Word (k : Nat) (G : Type) := Fin k × Bool → G
abbrev Order (k : Nat) := Fin k × Bool → Nat

def pair {k : Nat} (p : Fin k × Bool) := 2*p.1.val + (if p.2 then 1 else 0)

def legal {k : Nat} (o : Order k) := Injective o ∧ ∀ p, o p < 2*k

theorem pairLegal (k : Nat) : legal (@pair k) := by
  constructor
  · rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c <;> simp_all [pair, Fin.ext_iff] <;> omega
  · rintro ⟨i,b⟩
    cases b <;> simp [pair]
    omega

def mix {G : Type} {k : Nat} (o : Order k) (t : Nat) (a b : Word k G)
    (p : Fin k × Bool) := if o p < t then a p else b p

def row {G : Type} [Group G] {k : Nat} (o : Order k) (t : Nat) (a b : Word k G) : Bool := by
  classical
  exact decide (∃ g : G, ∀ i : Fin k, g * mix o t a b (i,false) ≠ mix o t a b (i,true))

def rows (G : Type) [Group G] [Fintype G] {k : Nat} (o : Order k) (t : Nat) :
    Finset (Word k G → Bool) := by
  classical
  exact univ.image (row o t)

def mid (G : Type) [Fintype G] : Finset (Finset G) := by
  classical
  exact (univ.erase ∅).erase univ

theorem mid_iff {G : Type} [Fintype G] (B : Finset G) : B ∈ mid G ↔ B ≠ univ ∧ B ≠ ∅ := by
  classical
  simp [mid]

abbrev States (G : Type) [Fintype G] := (mid G) × G
abbrev Code (G : Type) [Fintype G] := Option (States G)

def cap (q : Nat) := q*(2^q-2)+1

theorem cardStates (G : Type) [Group G] [Fintype G] :
    Fintype.card (States G) = Fintype.card G * (2 ^ Fintype.card G - 2) := by
  classical
  have h : (univ : Finset G) ≠ ∅ := Finset.univ_nonempty.ne_empty
  rw [Fintype.card_prod, Fintype.card_coe, Nat.mul_comm]
  congr 1
  unfold mid
  rw [card_erase_of_mem (by simpa using h), card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_finset]
  omega

theorem cardCode (G : Type) [Group G] [Fintype G] :
    Fintype.card (Code G) = cap (Fintype.card G) := by
  rw [Fintype.card_option, cardStates, cap]

theorem coverBound {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq C]
    (f : A → C) (d : B → C) (h : ∀ a, ∃ b, f a = d b) :
    (univ.image f).card ≤ (univ.image d).card := by
  apply card_le_card
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb⟩ := h a
  exact mem_image.mpr ⟨b, mem_univ _, hb.symm⟩

theorem image_lt {B C : Type*} [Fintype B] [DecidableEq C] (d : B → C)
    (h : ¬ Injective d) : (univ.image d).card < Fintype.card B := by
  have hle := card_image_le (s := (univ : Finset B)) (f := d)
  rw [card_univ] at hle
  refine lt_of_le_of_ne hle ?_
  intro he
  apply h
  have hi := card_image_iff.mp (he.trans (card_univ.symm))
  exact fun _ _ => hi (mem_univ _) (mem_univ _)

theorem smallWidth {G : Type} [Group G] [Fintype G] {k : Nat} (hk : k < Fintype.card G)
    (o : Order k) (t : Nat) : (rows G o t).card = 1 := by
  classical
  have hall (a b : Word k G) : row o t a b = true := by
    simp only [row, decide_eq_true_eq]
    let w := mix o t a b
    let B := univ.image (fun i : Fin k => w (i,true) * (w (i,false))⁻¹)
    have hB : B.card ≤ k := (card_image_le.trans_eq (by simp))
    have hne : B ≠ univ := fun h => by simp [h] at hB; omega
    obtain ⟨g, hg⟩ : ∃ g, g ∉ B := by simpa [Finset.eq_univ_iff_forall] using hne
    refine ⟨g, fun i he => hg (mem_image.mpr ⟨i, mem_univ _, ?_⟩)⟩
    change g * w (i,false) = w (i,true) at he
    simp [← he]
  have hfun (a : Word k G) : row o t a = fun _ => true := funext (hall a)
  rw [rows, show row o t = (fun _ : Word k G => fun _ => true) from funext hfun]
  rw [image_const univ_nonempty, card_singleton]

theorem cap_big {q : Nat} (hq : 2 ≤ q) : 2^q < cap q ∧ q < cap q := by
  have h : 4 ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
  have e : 2^q - 2 + 2 = 2^q := by omega
  unfold cap
  constructor <;> nlinarith only [e, h, hq, Nat.mul_le_mul hq (show 2 ≤ 2^q-2 by omega),
    Nat.mul_le_mul_right (2^q-2) hq, Nat.mul_le_mul_left q (show 2 ≤ 2^q-2 by omega)]

def early (k t : Nat) := univ.filter (fun i : Fin k => i.val < t/2)

def past {G : Type} [Group G] {k : Nat} (t : Nat) (a : Word k G) : Finset G := by
  classical
  exact (early k t).image (fun i => a (i,true) * (a (i,false))⁻¹)

def letter {G : Type} [Group G] {k : Nat} (t : Nat) (a : Word k G) : G :=
  if h : t/2 < k then a (⟨t/2,h⟩,false) else 1

def future {G : Type} [Group G] {k : Nat} (t : Nat) (x : G) (b : Word k G) : Finset G := by
  classical
  exact (early k t)ᶜ.image (fun i => b (i,true) *
    (if 2*i.val < t then x else b (i,false))⁻¹)

def decode {G : Type} [Group G] {k : Nat} (t : Nat) (B : Finset G) (x : G) (b : Word k G) : Bool := by
  classical
  exact decide (∃ g : G, g ∉ B ∧ g ∉ future t x b)

theorem earlyCard {k t : Nat} (ht : t ≤ 2*k) : (early k t).card = t/2 := by
  simp [early, Fin.card_filter_val_lt, Nat.min_eq_right (show t/2 ≤ k by omega)]

theorem pairRow {G : Type} [Group G] {k t : Nat} (a : Word k G) :
    row pair t a = decode t (past t a) (letter t a) := by
  classical
  funext b
  simp only [row, decode, decide_eq_decide]
  have ratio (g l r : G) : g * l = r ↔ r * l⁻¹ = g := by
    constructor
    · rintro rfl
      simp
    · rintro rfl
      simp
  have hit (g : G) :
      (∃ i : Fin k, g * mix pair t a b (i,false) = mix pair t a b (i,true)) ↔
        g ∈ past t a ∨ g ∈ future t (letter t a) b := by
    simp only [past, future, mem_image, mem_compl, early, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      by_cases he : i.val < t/2
      · left
        refine ⟨i,he,?_⟩
        simpa [mix, pair, show 2*i.val < t by omega, show 2*i.val+1 < t by omega] using
          (ratio _ _ _).mp hi
      · right
        refine ⟨i,he,?_⟩
        have hr : ¬ 2*i.val+1 < t := by omega
        by_cases hl : 2*i.val < t
        · have ei : i.val = t/2 := by omega
          have hk : t/2 < k := ei ▸ i.isLt
          have ee : (⟨t/2,hk⟩ : Fin k) = i := Fin.ext ei.symm
          simpa [mix, pair, hl, hr, letter, hk, ee] using (ratio _ _ _).mp hi
        · simpa [mix, pair, hl, hr] using (ratio _ _ _).mp hi
    · rintro (⟨i,he,hi⟩ | ⟨i,he,hi⟩)
      · refine ⟨i,(ratio _ _ _).mpr ?_⟩
        simpa [mix, pair, show 2*i.val < t by omega, show 2*i.val+1 < t by omega] using hi
      · refine ⟨i,(ratio _ _ _).mpr ?_⟩
        have hr : ¬ 2*i.val+1 < t := by omega
        by_cases hl : 2*i.val < t
        · have ei : i.val = t/2 := by omega
          have hk : t/2 < k := ei ▸ i.isLt
          have ee : (⟨t/2,hk⟩ : Fin k) = i := Fin.ext ei.symm
          simpa [mix, pair, hl, hr, letter, hk, ee] using hi
        · simpa [mix, pair, hl, hr] using hi
  exact exists_congr fun g => by simpa only [not_exists, not_or] using not_congr (hit g)

def readCode {G : Type} [Group G] [Fintype G] {k : Nat} (t : Nat) (c : Code G) : Word k G → Bool :=
  match c with
  | none => fun _ => false
  | some (B,x) => decode t B.val x

theorem decodeFull {G : Type} [Group G] [Fintype G] {k : Nat} (t : Nat) (x : G) :
    @decode G _ k t univ x = fun _ => false := by
  classical
  funext b
  simp [decode]

theorem lastWidth {G : Type} [Group G] [Fintype G] {k t : Nat} (j : Fin k)
    (ht : ∀ p : Fin k × Bool, p ≠ (j,true) → pair p < t) :
    (rows G (@pair k) t).card ≤ 2 ^ Fintype.card G := by
  classical
  let d := fun (v : G → Bool) (b : Word k G) => v (b (j,true))
  apply (coverBound (row pair t) d ?_).trans
    (card_image_le.trans_eq (by simp))
  intro a
  refine ⟨fun x => row pair t a (fun _ => x), ?_⟩
  funext b
  change row pair t a b = row pair t a (fun _ => b (j,true))
  have hm : mix pair t a b = mix pair t a (fun _ => b (j,true)) := by
    funext p
    by_cases he : p = (j,true)
    · subst p
      simp [mix]
    · simp [mix, ht p he]
  simp [row, hm]

theorem pairedBound {G : Type} [Group G] [Fintype G] {k t : Nat} (ht : t ≤ 2*k)
    (hq : 2 ≤ Fintype.card G) :
    (rows G (@pair k) t).card ≤ cap (Fintype.card G) ∧
    (k < max (Fintype.card G + 2) (2 * Fintype.card G - 1) →
      (rows G (@pair k) t).card < cap (Fintype.card G)) := by
  classical
  let q := Fintype.card G
  let m := t/2
  have hc : (early k t).card = m := earlyCard ht
  have hmk : m ≤ k := by dsimp [m]; omega
  have hp (a : Word k G) : (past t a).card ≤ m := card_image_le.trans_eq hc
  by_cases hz : m = 0
  · have hzero (a : Word k G) : past t a = ∅ := card_eq_zero.mp (by have := hp a; omega)
    have h := coverBound (row (@pair k) t) (fun x : G => @decode G _ k t ∅ x)
      (fun a => ⟨letter t a, by simpa [hzero] using pairRow (t := t) a⟩)
    have hh : (rows G (@pair k) t).card ≤ q := h.trans (card_image_le.trans_eq card_univ)
    have hlt := hh.trans_lt (cap_big hq).2
    exact ⟨hlt.le, fun _ => hlt⟩
  have hnem (a : Word k G) : past t a ≠ ∅ := by
    have he : (early k t).Nonempty := card_pos.mp (by omega)
    exact (he.image _).ne_empty
  have rep (a : Word k G) : ∃ c : Code G, row pair t a = readCode t c := by
    by_cases hf : past t a = univ
    · exact ⟨none, by rw [pairRow, hf, decodeFull]; rfl⟩
    · exact ⟨some (⟨past t a, (mid_iff _).mpr ⟨hf,hnem a⟩⟩,letter t a), pairRow a⟩
  have hb := coverBound (row pair t) (@readCode G _ _ k t) rep
  have hcap : (rows G (@pair k) t).card ≤ cap q :=
    hb.trans (card_image_le.trans_eq (card_univ.trans (cardCode G)))
  refine ⟨hcap, fun hk => ?_⟩
  by_cases hm : m < q
  · have rep' (a : Word k G) : ∃ c : States G, row pair t a = readCode t (some c) := by
      have hf := ((past t a).card_lt_iff_ne_univ).mp ((hp a).trans_lt hm)
      exact ⟨(⟨past t a, (mid_iff _).mpr ⟨hf,hnem a⟩⟩, letter t a), pairRow a⟩
    have hb' := coverBound (row pair t) (fun c : States G => @readCode G _ _ k t (some c)) rep'
    have : (rows G (@pair k) t).card ≤ q * (2^q-2) :=
      hb'.trans (card_image_le.trans_eq (card_univ.trans (cardStates G)))
    exact Nat.lt_succ_of_le this
  obtain ⟨y,hy⟩ := Fintype.exists_ne_of_one_lt_card hq (1 : G)
  have hs : ({1} : Finset G) ∈ mid G := (mid_iff _).mpr
    ⟨(card_lt_iff_ne_univ _).mp (by simpa using (show 1 < Fintype.card G from hq)), by simp⟩
  let B : mid G := ⟨{1},hs⟩
  have collide (h : @decode G _ k t B.val y = decode t B.val 1) :
      (rows G (@pair k) t).card < cap q := by
    have hn : ¬ Injective (@readCode G _ _ k t) := by
      intro hi
      have eqc := @hi (some (B,y)) (some (B,1)) h
      exact hy (congrArg Prod.snd (Option.some.inj eqc))
    exact hb.trans_lt ((image_lt _ hn).trans_eq (cardCode G))
  by_cases hfew : k-m < q-1
  · apply collide
    have he (x : G) (b : Word k G) : decode t B.val x b = true := by
      have hF : (future t x b).card ≤ k-m := card_image_le.trans_eq (by simp [card_compl, hc])
      have hu : (B.val ∪ future t x b).card < q := by
        have := card_union_le B.val (future t x b)
        have h1 : B.val.card = 1 := by simp [B]
        omega
      have hn := (card_lt_iff_ne_univ _).mp hu
      simpa [decode, eq_univ_iff_forall] using hn
    exact funext fun b => (he y b).trans (he 1 b).symm
  by_cases hev : t = 2*m
  · apply collide
    have ef (b : Word k G) : future t y b = future t 1 b := by
      unfold future
      apply image_congr
      intro i hi
      have hn : ¬ i.val < m := by simpa [early, m] using hi
      simp [show ¬2*i.val<t by omega]
    funext b
    simp [decode, ef]
  have hsmall : k ≤ m+1 := by change k < max (q+2) (2*q-1) at hk; omega
  have hmval : t/2 = m := rfl
  have hlast : m < k := by omega
  let j : Fin k := ⟨m,hlast⟩
  apply (lastWidth j ?_).trans_lt (cap_big hq).1
  rintro ⟨i,v⟩ hv
  have hi : i.val ≤ m := by omega
  cases v
  · simp [pair]; omega
  · have hne : i ≠ j := by rintro rfl; exact hv rfl
    have hne' : i.val ≠ m := fun h => hne (Fin.ext h)
    simp [pair]; omega

theorem cutCard {k t : Nat} (o : Order k) (ho : legal o) (ht : t ≤ 2*k) :
    (univ.filter (fun p => o p < t)).card = t := by
  classical
  let f (p : Fin k × Bool) : Fin (2*k) := ⟨o p,ho.2 p⟩
  have hf : Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ he => ho.1 (congrArg Fin.val he), by simp [Nat.mul_comm]⟩
  let U := univ.filter (fun p => o p < t)
  let e (p : U) : Fin t := ⟨o p.val, (mem_filter.mp p.property).2⟩
  have he : Bijective e := by
    constructor
    · exact fun _ _ h => Subtype.ext (ho.1 (congrArg Fin.val h))
    · intro v
      obtain ⟨p,hp⟩ := hf.2 (⟨v.val,by omega⟩ : Fin (2*k))
      have heq : o p = v.val := congrArg Fin.val hp
      exact ⟨⟨p, mem_filter.mpr ⟨mem_univ _,by simp [heq]⟩⟩,Fin.ext heq⟩
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_of_bijective he

theorem cutData {k q : Nat} (o : Order k) (ho : legal o) (ht : 2*q+1 ≤ 2*k) :
    ∃ (D : Finset (Fin k)) (j : Fin k) (s : Fin k → Bool),
      D.card = q ∧ j ∉ D ∧
      (∀ i ∈ D, o (i,s i) < 2*q+1) ∧ o (j,s j) < 2*q+1 ∧
      ∀ i ∉ D, ¬o (i,!(s i)) < 2*q+1 := by
  classical
  let t := 2*q+1
  let F := univ.filter fun i : Fin k => o (i,false) < t
  let T := univ.filter fun i : Fin k => o (i,true) < t
  have hu : univ.filter (fun p => o p < t) =
      (F ×ˢ {false}) ∪ (T ×ˢ {true}) := by
    ext ⟨i,b⟩
    cases b <;> simp [F,T]
  have hd : Disjoint (F ×ˢ {false}) (T ×ˢ {true}) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,b⟩
    cases b <;> simp
  have hc := cutCard o ho ht
  change (univ.filter (fun p => o p < t)).card = 2*q+1 at hc
  rw [hu,card_union_of_disjoint hd] at hc
  simp only [card_product,card_singleton,Nat.mul_one] at hc
  have hsum := card_union_add_card_inter F T
  have hsub : F ∩ T ⊆ F ∪ T := fun i hi => mem_union_left T (mem_inter.mp hi).1
  have hle := card_le_card hsub
  obtain ⟨D,hdD,hDu,hD⟩ := exists_subsuperset_card_eq hsub
    (show (F ∩ T).card ≤ q by omega) (show q ≤ (F ∪ T).card by omega)
  obtain ⟨j,hj,hjD⟩ : ∃ j ∈ F ∪ T, j ∉ D := by
    by_contra! h
    have hh := card_le_card h
    omega
  let s (i : Fin k) := decide (i ∈ T)
  have hs (i : Fin k) (hi : i ∈ F ∪ T) : o (i,s i) < t := by
    by_cases ht' : i ∈ T
    · simpa [s,ht'] using (mem_filter.mp ht').2
    · have hf : i ∈ F := (mem_union.mp hi).resolve_right ht'
      simpa [s,ht'] using (mem_filter.mp hf).2
  refine ⟨D,j,s,hD,hjD,fun i hi => hs i (hDu hi),hs j hj,?_⟩
  intro i hi h
  apply hi
  apply hdD
  by_cases hT : i ∈ T
  · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa [s,hT,t] using h⟩,hT⟩
  · exact False.elim (hT (mem_filter.mpr ⟨mem_univ _,by simpa [s,hT,t] using h⟩))

theorem matchAvoid {I G : Type} [Fintype I] [Nontrivial G]
    (S : Finset G) (c : I → G → G) (v : I → G) (hc : ∀ i, Injective (c i))
    (hn : S.card ≤ Fintype.card I)
    (hd : ∀ g ∈ S, ∃ i, c i g ≠ v i) :
    ∃ z : I → G, (∀ i, z i ≠ v i) ∧ ∀ g ∈ S, ∃ i, z i = c i g := by
  classical
  let r (g : S) (i : I) := c i g.val ≠ v i
  obtain ⟨f,hf,hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp (by
    intro A
    by_cases h2 : 1 < A.card
    · obtain ⟨g,hg,h,hh,hgh⟩ := Finset.one_lt_card.mp h2
      have ha : (univ.filter fun i => ∃ a ∈ A, r a i) = univ := by
        apply eq_univ_iff_forall.mpr
        intro i
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        by_cases he : c i g.val = v i
        · exact ⟨h,hh,fun he' => hgh (Subtype.ext (hc i (he.trans he'.symm)))⟩
        · exact ⟨g,hg,he⟩
      rw [ha,card_univ]
      exact (card_le_univ A).trans ((Fintype.card_coe S).le.trans hn)
    · by_cases hz : A = ∅
      · simp [hz]
      · obtain ⟨g,hg⟩ := Finset.nonempty_iff_ne_empty.mpr hz
        obtain ⟨i,hi⟩ := hd g g.property
        have hp := card_pos.mpr (show (univ.filter fun j => ∃ a ∈ A, r a j).Nonempty from
          ⟨i,mem_filter.mpr ⟨mem_univ _,g,hg,hi⟩⟩)
        omega)
  let z (i : I) := if h : ∃ a, f a = i then c i (Classical.choose h).val
    else Classical.choose (exists_ne (v i))
  have zf (a : S) : z (f a) = c (f a) a.val := by
    have he : ∃ b, f b = f a := ⟨a,rfl⟩
    simp only [z,dite_eq_left he,hf (Classical.choose_spec he)]
  refine ⟨z,?_, fun g hg => ⟨f ⟨g,hg⟩,zf ⟨g,hg⟩⟩⟩
  intro i
  by_cases he : ∃ a, f a = i
  · obtain ⟨a,rfl⟩ := he
    rw [zf]
    exact hr a
  · simpa only [z,dite_eq_right he] using Classical.choose_spec (exists_ne (v i))

def mark {G : Type} [Group G] (s : Bool) (x g : G) := if s then g⁻¹*x else g*x

theorem markInj {G : Type} [Group G] (s : Bool) (x : G) : Injective (mark s x) := by
  intro g h he
  cases s <;> simpa [mark] using he

theorem letterInj {G : Type} [Group G] (s : Bool) (g : G) :
    Injective (fun x : G => mark s x g) := by
  intro x y he
  cases s <;> simpa [mark] using he

theorem markEq {G : Type} [Group G] (w : Bool → G) (s : Bool) (g : G) :
    g * w false = w true ↔ w (!s) = mark s (w s) g := by
  cases s
  · exact eq_comm
  · exact eq_inv_mul_iff_mul_eq.symm

def probe {G : Type} [Group G] {k : Nat} (D : Finset (Fin k)) (s : Fin k → Bool)
    (z : (Dᶜ : Finset (Fin k)) → G) (p : Fin k × Bool) : G :=
  if h : p.1 ∈ D then 1 else if p.2 = s p.1 then 1 else z ⟨p.1, mem_compl.mpr h⟩

def symbol {G : Type} [Group G] {k : Nat} (s : Fin k → Bool) (j i : Fin k) (x g : G) :=
  mark (s i) (if i = j then x else 1) g

theorem assignLabels {G : Type} [Group G] [Fintype G] {k : Nat}
    (D : Finset (Fin k)) (hD : D.card = Fintype.card G) (S : Finset G) (hn : S ≠ univ) :
    ∃ v : Fin k → G, ∀ g, g ∉ S ↔ ∃ i ∈ D, v i = g := by
  classical
  obtain ⟨g₀,h₀⟩ : ∃ g, g ∉ S := by simpa [eq_univ_iff_forall] using hn
  let e : D ≃ G := Fintype.equivOfCardEq ((Fintype.card_coe D).trans hD)
  let v (i : Fin k) := if h : i ∈ D then
    (if e ⟨i,h⟩ ∈ S then g₀ else e ⟨i,h⟩) else g₀
  refine ⟨v,fun g => ⟨fun hg => ?_,?_⟩⟩
  · let i := e.symm g
    have he : e i = g := e.apply_symm_apply _
    exact ⟨i.val,i.property,by simp only [v,dite_eq_left i.property, he, ite_eq_right hg]⟩
  · rintro ⟨i,hi,rfl⟩
    simp only [v,dite_eq_left hi]
    split <;> assumption

theorem realize {G : Type} [Group G] [Fintype G] {k t : Nat} (o : Order k)
    (D : Finset (Fin k)) (j : Fin k) (s : Fin k → Bool)
    (hD : D.card = Fintype.card G)
    (hd : ∀ i ∈ D, o (i,s i) < t) (hj : o (j,s j) < t)
    (hl : ∀ i ∉ D, ¬o (i,!(s i)) < t) (S : Finset G) (hn : S ≠ univ) (x : G) :
    ∃ a : Word k G, ∀ z : (Dᶜ : Finset (Fin k)) → G,
      row o t a (probe D s z) = true ↔
      ∃ g ∈ S, ∀ i : (Dᶜ : Finset (Fin k)), z i ≠ symbol s j i.val x g := by
  classical
  obtain ⟨v,hv⟩ := assignLabels D hD S hn
  let a (p : Fin k × Bool) : G := if p.2 = s p.1 then
    (if p.1 ∈ D then (if s p.1 then v p.1 else (v p.1)⁻¹)
     else if p.1 = j then x else 1) else 1
  refine ⟨a,fun z => ?_⟩
  let w := mix o t a (probe D s z)
  have hdone (i : Fin k) (hi : i ∈ D) (g : G) :
      g * w (i,false) = w (i,true) ↔ v i = g := by
    rw [markEq (fun b => w (i,b)) (s i) g]
    have hother : w (i,!(s i)) = 1 := by
      simp [w,mix,a,probe,hi]
    rw [hother]
    have hbase : w (i,s i) = if s i then v i else (v i)⁻¹ := by
      simp [w,mix,hd i hi,a,hi]
    rw [hbase]
    cases s i <;> simp [mark,eq_comm, mul_inv_eq_one,inv_mul_eq_one]
  have hlive (i : (Dᶜ : Finset (Fin k))) (g : G) :
      g * w (i.val,false) = w (i.val,true) ↔ z i = symbol s j i.val x g := by
    have hi := mem_compl.mp i.property
    rw [markEq (fun b => w (i.val,b)) (s i.val) g]
    have hother : w (i.val,!(s i.val)) = z i := by
      simp [w,mix,hl i.val hi,probe,hi]
    have hbase : w (i.val,s i.val) = if i.val = j then x else 1 := by
      by_cases h : i.val = j
      · have hh : o (i.val,s i.val) < t := h ▸ hj
        simp [w,mix,hh,a,hi]
      · simp [w,mix,a,probe,hi,h]
    rw [hother,hbase]
    rfl
  simp only [row,decide_eq_true_eq]
  apply exists_congr
  intro g
  change (∀ i : Fin k, g * w (i,false) ≠ w (i,true)) ↔ _
  constructor
  · intro hall
    refine ⟨?_,fun i => fun he => hall i.val ((hlive i g).mpr he)⟩
    by_contra h
    obtain ⟨i,hi,hg⟩ := (hv g).mp h
    exact hall i ((hdone i hi g).mpr hg)
  · rintro ⟨hg,hz⟩ i he
    by_cases hi : i ∈ D
    · exact (hv g).mpr ⟨i,hi,(hdone i hi g).mp he⟩ hg
    · let i' : (Dᶜ : Finset (Fin k)) := ⟨i,mem_compl.mpr hi⟩
      exact hz i' ((hlive i' g).mp he)

theorem recover {I G : Type} [Fintype I] [Nontrivial G] (S T : Finset G)
    (c d : I → G → G) (hd : ∀ i, Injective (d i)) (ht : T.card ≤ Fintype.card I)
    (h : ∀ z : I → G, (∃ g ∈ S, ∀ i, z i ≠ c i g) → ∃ g ∈ T, ∀ i, z i ≠ d i g) :
    ∀ g ∈ S, ∃ a ∈ T, ∀ i, d i a = c i g := by
  classical
  intro g hg
  by_contra! hh
  obtain ⟨z,havoid,hcover⟩ := matchAvoid T d (fun i => c i g) hd ht hh
  obtain ⟨a,ha,hz⟩ := h z ⟨g,hg,havoid⟩
  obtain ⟨i,hi⟩ := hcover a ha
  exact hz i hi

def survivors {G : Type} [Fintype G] : Code G → Finset G
  | none => ∅
  | some (B,_) => B.val

def key {G : Type} [Group G] [Fintype G] : Code G → G
  | none => 1
  | some (_,x) => x

theorem survivorsProper {G : Type} [Group G] [Fintype G] (c : Code G) : survivors c ≠ univ := by
  cases c with
  | none => exact univ_nonempty.ne_empty.symm
  | some p => exact ((mid_iff _).mp p.1.property).1

theorem codeExt {G : Type} [Group G] [Fintype G] (a b : Code G)
    (hs : survivors a = survivors b) (hx : (survivors a).Nonempty → key a = key b) :
    a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some p => exact (((mid_iff _).mp p.1.property).2 hs.symm).elim
  | some p =>
    have hp : p.1.val.Nonempty := nonempty_iff_ne_empty.mpr (((mid_iff _).mp p.1.property).2)
    cases b with
    | none => exact (hp.ne_empty hs).elim
    | some r => exact congrArg some (Prod.ext (Subtype.ext hs) (hx hp))

theorem lower {G : Type} [Group G] [Fintype G] {k : Nat} (o : Order k) (ho : legal o)
    (hq : 2 ≤ Fintype.card G)
    (hk : max (Fintype.card G + 2) (2 * Fintype.card G - 1) ≤ k) :
    cap (Fintype.card G) ≤ (rows G o (2*Fintype.card G+1)).card := by
  classical
  let q := Fintype.card G
  let t := 2*q+1
  change max (q+2) (2*q-1) ≤ k at hk
  change 2 ≤ q at hq
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hq
  obtain ⟨D,j,s,hD,hjD,hd,hj,hl⟩ := cutData (q := q) o ho (by omega)
  let L := Dᶜ
  let J : L := ⟨j,mem_compl.mpr hjD⟩
  have hL : Fintype.card L = k-q := by rw [Fintype.card_coe,card_compl,hD,Fintype.card_fin]
  obtain ⟨u,hu⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card L by omega) J
  have hu' : u.val ≠ j := fun e => hu (Subtype.ext e)
  have hreal (c : Code G) := realize o D j s hD hd hj hl (survivors c) (survivorsProper c) (key c)
  let a (c : Code G) := Classical.choose (hreal c)
  have ha (c : Code G) := Classical.choose_spec (hreal c)
  let E (c : Code G) := row o t (a c)
  let sym (c : Code G) (i : L) := symbol s j i.val (key c)
  have hsem (c : Code G) (z : L → G) :
      E c (probe D s z) = true ↔ ∃ g ∈ survivors c, ∀ i : L, z i ≠ sym c i g := ha c z
  have hcard (c : Code G) : (survivors c).card ≤ Fintype.card L := by
    have hlt := ((survivors c).card_lt_iff_ne_univ).mpr (survivorsProper c)
    change (survivors c).card < q at hlt
    omega
  have retrieve (c d : Code G) (he : E c = E d) (g : G) (hg : g ∈ survivors c) :
      g ∈ survivors d ∧ key c = key d := by
    obtain ⟨g',hg',hs⟩ := recover (survivors c) (survivors d) (sym c) (sym d)
      (fun i => markInj _ _) (hcard d)
      (fun z hz => (hsem d z).mp (he ▸ (hsem c z).mpr hz)) g hg

    have hgu := hs u
    simp only [sym,symbol,ite_eq_right hu'] at hgu
    have hg'e := markInj _ _ hgu
    subst g'
    refine ⟨hg',?_⟩
    have hj' := hs J
    simp only [sym,symbol,J] at hj'
    exact (letterInj _ _ hj').symm
  have hinj : Injective E := by
    intro c d he
    refine codeExt c d (Finset.Subset.antisymm (fun g hg => (retrieve c d he g hg).1)
      (fun g hg => (retrieve d c he.symm g hg).1)) ?_
    rintro ⟨g,hg⟩
    exact (retrieve c d he g hg).2
  have hsub : univ.image E ⊆ rows G o t := by
    intro r hr
    obtain ⟨c,_,rfl⟩ := mem_image.mp hr
    exact mem_image.mpr ⟨a c,mem_univ _,rfl⟩
  simpa only [card_image_of_injective _ hinj,card_univ,cardCode] using card_le_card hsub

def rawPair {k : Nat} : Order k :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  fun p => 2*p.1.val + (if p.2 then 1 else 0)

def rawRow {G : Type} [Group G] [Fintype G] {k : Nat} (o : Order k) (t : Nat) (a b : Word k G) : Bool :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let v := fun p => if o p < t then a p else b p
  decide (∃ g : G, ∀ i : Fin k, g * v (i,false) ≠ v (i,true))

def rawRows (G : Type) [Group G] [Fintype G] {k : Nat} (o : Order k) (t : Nat) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ((Finset.univ : Finset (Word k G)).image (rawRow o t)).card

theorem pairCompat (k : Nat) : @rawPair k = pair := by
  funext p
  rcases p with ⟨i,b⟩
  cases b <;> simp [rawPair,pair]

theorem rowCompat {G : Type} [Group G] [Fintype G] {k : Nat} (o : Order k) (t : Nat) :
    @rawRow G _ _ k o t = row o t := by
  funext a b
  simp only [rawRow,row,decide_eq_decide]
  apply exists_congr
  intro g
  apply forall_congr'
  intro i
  by_cases hl : o (i,false) < t <;> by_cases hr : o (i,true) < t <;>
    simp [mix,hl,hr]

theorem rowsCompat (G : Type) [Group G] [Fintype G] {k : Nat} (o : Order k) (t : Nat) :
    rawRows G o t = (rows G o t).card := by
  classical
  unfold rawRows rows
  apply congrArg Finset.card
  ext r
  simp only [mem_image,mem_univ,true_and,rowCompat]

end
end PEqualNP.Outside.L_lib_3272_aux

open PEqualNP.Outside.L_lib_3272_aux in
theorem PEqualNP.Outside.L_lib_3272 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (G : Type) [Group G] [Fintype G] (k : Nat),
  let q := Fintype.card G
  let pos := (Fin k × Bool)
  let word := pos → G
  let legal := fun (o : pos → Nat) => Function.Injective o ∧ ∀ p, o p < 2*k
  let residual := fun (o : pos → Nat) (t : Nat) (a b : word) =>
    let v := fun p => if o p < t then a p else b p
    decide (∃ g : G, ∀ i : Fin k, g * v (i,false) ≠ v (i,true))
  let width := fun (o : pos → Nat) (t : Nat) =>
    ((Finset.univ : Finset word).image (residual o t)).card
  let paired := fun (p : pos) => 2*p.1.val + (if p.2 then 1 else 0)
  let cap := q*(2^q-2)+1
  2 ≤ q →
    (legal paired ∧ ∀ t ≤ 2*k, width paired t ≤ cap) ∧
    ((∃ o : pos → Nat, legal o ∧ ∀ t ≤ 2*k, width o t < cap) ↔
      k < max (q+2) (2*q-1)) ∧
    (k < q → ∀ (o : pos → Nat) (t : Nat), width o t = 1)) := by
  classical
  intro G instG instF k
  dsimp only
  intro hq
  let q := Fintype.card G
  change (legal (@rawPair k) ∧ ∀ t ≤ 2*k, rawRows G (@rawPair k) t ≤ cap q) ∧
    ((∃ o : Order k, legal o ∧ ∀ t ≤ 2*k, rawRows G o t < cap q) ↔
      k < max (q+2) (2*q-1)) ∧
    (k < q → ∀ (o : Order k) t, rawRows G o t = 1)
  simp only [pairCompat,rowsCompat]
  refine ⟨⟨pairLegal k,fun _ ht => (pairedBound ht hq).1⟩,⟨?_,?_⟩,smallWidth⟩
  · rintro ⟨o,ho,h⟩
    by_contra! hk
    have ht : 2*q+1 ≤ 2*k := by omega
    exact (h _ ht).not_ge (lower o ho hq hk)
  · intro hk
    exact ⟨pair,pairLegal k,fun _ ht => (pairedBound ht hq).2 hk⟩
