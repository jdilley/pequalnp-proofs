import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3066

open Finset

variable {p q : Nat}
abbrev Table (p q : Nat) := Fin q → Fin p → Fin q
def Us (T : Table p q) (x : Fin p) : Prop :=
  ∃ a d : Fin q, (∀ y, T a y = T a x → y = x) ∧ ∀ y, T d y ≠ T a x
noncomputable def U (T : Table p q) : Finset (Fin p) := by
  classical
  exact univ.filter (Us T)

lemma memU (T : Table p q) (x : Fin p) : x ∈ U T ↔ Us T x := by
  classical
  simp [U]

def Ext (T : Table p q) (z : Fin q) : Prop :=
  (∀ a, ∃ x, T a x = z) ∧
  (∀ b : Fin q, b ≠ z → ∃! a : Fin q, ∀ x, T a x ≠ b) ∧
  (∀ a b : Fin q, b ≠ z → (∃ x, T a x = b) → ∃! x : Fin p, T a x = b) ∧
  ∀ (a c : Fin q) (x : Fin p), T a x ≠ z → T c x ≠ z → a=c

abbrev Pair (q : Nat) := (_ : Fin q) × Fin q

def cap (s : Finset (Fin q)) (m : Fin q → Fin q) : Finset (Pair q) :=
  s.sigma fun b => univ.erase (m b)

lemma sizeCap (s : Finset (Fin q)) (m : Fin q → Fin q) :
    (cap s m).card = s.card * (q-1) := by
  simp [cap, Finset.card_sigma, Finset.card_erase_of_mem]

lemma inCap (s : Finset (Fin q)) (m : Fin q → Fin q) (i : Pair q) :
    i ∈ cap s m ↔ i.1 ∈ s ∧ i.2 ≠ m i.1 := by
  simp [cap]

lemma attain (hq : 3 ≤ q) (k : Nat) (hp : k ≤ p) (hk : k ≤ (q-1)^2) :
    ∃ T : Table p q, k ≤ (U T).card := by
  classical
  let z : Fin q := ⟨0, by omega⟩
  let s := (univ : Finset (Fin q)).erase z
  let C := s ×ˢ s
  have hc : C.card = (q-1)^2 := by
    simp [C, s, card_erase_of_mem, pow_two]
  let e (i : Fin k) : ↥C := C.equivFin.symm ⟨i.val, by have := i.isLt; omega⟩
  have ei : Function.Injective e := by
    intro i j h
    exact Fin.ext (congrArg (Fin.val : Fin C.card → Nat) (C.equivFin.symm.injective h))
  let T : Table p q := fun a x => if h : x.val < k then
    let v := (e ⟨x.val,h⟩).val
    if a = v.1 then v.2 else z
    else z
  refine ⟨T, ?_⟩
  let cast (i : Fin k) : Fin p := i.castLE hp
  have good (i : Fin k) : cast i ∈ U T := by
    apply (memU _ _).2
    let a := (e i).val.1
    let b := (e i).val.2
    have hmem := (e i).property
    have ha : a ≠ z := (mem_erase.mp (mem_product.mp hmem).1).1
    have hb : b ≠ z := (mem_erase.mp (mem_product.mp hmem).2).1
    have hval : T a (cast i) = b := by simp [T,cast,a,b,i.isLt]
    refine ⟨a,z,?_,?_⟩
    · intro y hy
      rw [hval] at hy
      by_cases h : y.val < k
      · let j : Fin k := ⟨y.val,h⟩
        have hy' : (if a = (e j).val.1 then (e j).val.2 else z) = b := by
          simpa [T,h,j] using hy
        split at hy'
        next he =>
          have heq : e i = e j := Subtype.ext (Prod.ext he hy'.symm)
          exact Fin.ext (congrArg Fin.val (ei heq)).symm
        next => exact (hb hy'.symm).elim
      · exact (hb (by simpa [T,h] using hy.symm)).elim
    · intro y
      rw [hval]
      have hzero : T z y = z := by
        by_cases h : y.val < k
        · have hn := (mem_erase.mp (mem_product.mp (e ⟨y.val,h⟩).property).1).1
          simp [T,h,Ne.symm hn]
        · simp [T,h]
      simpa only [hzero] using hb.symm
  have hn := card_le_card_of_injOn (s := univ) (t := U T) cast (fun i _ => good i)
    (fun i _ j _ h => Fin.ext (congrArg (Fin.val : Fin p → Nat) h))
  simpa using hn

lemma analyze (hq : 3 ≤ q) (hpq : q < p) (T : Table p q) :
    (U T).card ≤ (q-1)^2 ∧ ((U T).card = (q-1)^2 ↔ ∃ z, Ext T z) := by
  classical
  let zero : Fin q := ⟨0,by omega⟩
  let w (x : Fin p) := if h : Us T x then h.choose else zero
  have hw (x : Fin p) (hx : x ∈ U T) :
      (∀ y, T (w x) y = T (w x) x → y=x) ∧ ∃ d, ∀ y, T d y ≠ T (w x) x := by
    have h : Us T x := (memU _ _).1 hx
    obtain ⟨d,hs,hd⟩ := h.choose_spec
    have hwx : w x = h.choose := by simp [w,h]
    rw [hwx]
    exact ⟨hs,d,hd⟩
  let f (x : Fin p) : Pair q := ⟨T (w x) x, w x⟩
  let I := (U T).image f
  have hcI : I.card = (U T).card := by
    apply card_image_iff.mpr
    intro x hx y hy h
    have ha : w x = w y := congrArg (fun i : Pair q => i.2) h
    have hb : T (w x) x = T (w y) y := congrArg Sigma.fst h
    exact (hw y hy).1 _ (ha ▸ hb)
  let miss (b a : Fin q) := ∀ x, T a x ≠ b
  let m (b : Fin q) := if h : ∃ a, miss b a then h.choose else zero
  have hm {b : Fin q} (h : ∃ a, miss b a) : miss b (m b) := by simp [m,h,h.choose_spec]
  have hf (x : Fin p) (hx : x ∈ U T) : w x ≠ m (T (w x) x) := by
    intro he
    have hd := hm (hw x hx).2 x
    exact hd (congrArg (fun a => T a x) he.symm)
  have univcase (z : Fin q) (hz : ∀ a, ∃ x, T a x = z) :
      (U T).card ≤ (q-1)^2 ∧ ((U T).card = (q-1)^2 ↔ Ext T z) := by
    let s := (univ : Finset (Fin q)).erase z
    let C := cap s m
    have hcap : C.card = (q-1)^2 := by simp [C,sizeCap,s,card_erase_of_mem,pow_two]
    have hnz (x : Fin p) (hx : x ∈ U T) : T (w x) x ≠ z := by
      obtain ⟨d,hd⟩ := (hw x hx).2
      obtain ⟨y,hy⟩ := hz d
      exact fun h => hd y (hy.trans h.symm)
    have hsub : I ⊆ C := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact (inCap _ _ _).2 ⟨mem_erase.mpr ⟨hnz x hx,mem_univ _⟩,hf x hx⟩
    refine ⟨by rw [← hcI, ← hcap]; exact card_le_card hsub, ?_⟩
    constructor
    · intro he
      have eqIC : I = C := eq_of_subset_of_card_le hsub (by omega)
      have hit (a b : Fin q) (hb : b ≠ z) (ha : a ≠ m b) :
          ∃ x ∈ U T, w x = a ∧ T a x = b := by
        have hi : (⟨b,a⟩ : Pair q) ∈ C := (inCap _ _ _).2
          ⟨mem_erase.mpr ⟨hb,mem_univ _⟩,ha⟩
        rw [← eqIC] at hi
        obtain ⟨x,hx,hf'⟩ := mem_image.mp hi
        have wa : w x = a := congrArg (fun i : Pair q => i.2) hf'
        exact ⟨x,hx,wa,wa ▸ congrArg Sigma.fst hf'⟩
      have fullMiss (b : Fin q) (hb : b ≠ z) : miss b (m b) := by
        obtain ⟨a,ha⟩ : ∃ a : Fin q, a ≠ m b := by
          by_cases h : zero = m b
          · exact ⟨⟨1,by omega⟩,by rw [← h]; simp [zero]⟩
          · exact ⟨zero,h⟩
        obtain ⟨x,hx,wa,tx⟩ := hit a b hb ha
        rw [← wa] at tx
        rw [← tx]
        exact hm (hw x hx).2
      have used (a : Fin q) (x : Fin p) (hn : T a x ≠ z) : w x = a ∧ x ∈ U T := by
        have hm' := fullMiss _ hn
        have ha : a ≠ m (T a x) := fun h => hm' x (congrArg (fun c => T c x) h.symm)
        obtain ⟨y,hy,way,ty⟩ := hit a _ hn ha
        have eqxy : x = y := (hw y hy).1 x (by simpa [way] using ty.symm)
        exact eqxy ▸ ⟨way,hy⟩
      refine ⟨hz,?_,?_,?_⟩
      · intro b hb
        refine ⟨m b, fullMiss b hb, ?_⟩
        intro a ha
        by_contra h
        obtain ⟨x,_,_,hx⟩ := hit a b hb h
        exact ha x hx
      · rintro a b hb ⟨x,hx⟩
        have ⟨wx,ux⟩ := used a x (by rwa [hx])
        exact ⟨x,hx,fun y hy => (hw x ux).1 y (by simpa [wx] using hy.trans hx.symm)⟩
      · intro a c x ha hc
        exact (used a x ha).1.symm.trans (used c x hc).1
    · rintro ⟨_,hmiss,hsing,hcol⟩
      suffices C ⊆ I by
        have := Subset.antisymm hsub this
        rw [← hcI,this,hcap]
      intro i hi
      obtain ⟨hb,ha⟩ := (inCap _ _ _).1 hi
      have bn := (mem_erase.mp hb).1
      obtain ⟨d,hd,hu⟩ := hmiss i.1 bn
      have dm : m i.1 = d := hu _ (hm ⟨d,hd⟩)
      have present : ∃ x, T i.2 x = i.1 := by
        by_contra! hn
        exact ha ((hu _ hn).trans dm.symm)
      obtain ⟨x,hx,uniq⟩ := hsing _ _ bn present
      have ux : x ∈ U T := (memU _ _).2
        ⟨i.2,d,fun y hy => uniq y (hy.trans hx),fun y => by rw [hx]; exact hd y⟩
      have wx := hcol (w x) i.2 x (hnz x ux) (by rwa [hx])
      apply mem_image.mpr
      refine ⟨x,ux,?_⟩
      cases i
      dsimp only [f]
      rw [wx, hx]
  by_cases hall : ∃ z, ∀ a, ∃ x, T a x = z
  · obtain ⟨z,hz⟩ := hall
    exact ⟨(univcase z hz).1,fun h => ⟨z,(univcase z hz).2.mp h⟩,
      fun ⟨z',ex⟩ => (univcase z' ex.1).2.mpr ex⟩
  · have hmAll (b : Fin q) : miss b (m b) := by
      apply hm
      by_contra! h
      exact hall ⟨b,fun a => by by_contra! hn; exact h a hn⟩
    have rep (a : Fin q) : ∃ x y, x ≠ y ∧ T a x = T a y :=
      Fintype.exists_ne_map_eq_of_card_lt _ (by simpa using hpq)
    choose x y hne heq using rep
    let r (a : Fin q) : Pair q := ⟨T a (x a),a⟩
    let R := univ.image r
    have hR : R.card = q := by
      rw [show R = univ.image r from rfl,card_image_of_injective]
      · simp
      · intro a b h
        exact congrArg (fun j : Pair q => j.2) h
    let C := cap univ m
    have sc : C.card = q*(q-1) := by simp [C,sizeCap]
    have sr : R ⊆ C := by
      rintro i hi
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      apply (inCap _ _ _).2
      refine ⟨mem_univ _,?_⟩
      exact fun h => hmAll _ (x a) (by rw [← h])
    have si : I ⊆ C \ R := by
      intro i hi
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      apply mem_sdiff.mpr
      refine ⟨(inCap _ _ _).2 ⟨mem_univ _, hf u hu⟩,?_⟩
      intro hr
      obtain ⟨a,_,he⟩ := mem_image.mp hr
      have wa : a = w u := congrArg (fun j : Pair q => j.2) he
      have eqx : T a (x a) = T (w u) u := congrArg Sigma.fst he
      have xu := (hw u hu).1 (x a) (by simpa [← wa] using eqx)
      have yu := (hw u hu).1 (y a) (by simpa [← wa] using (heq a).symm.trans eqx)
      exact hne a (xu.trans yu.symm)
    have num := card_le_card si
    rw [card_sdiff_of_subset sr,sc,hR,hcI] at num
    have eq1 : q-1+1 = q := by omega
    have lt : (U T).card < (q-1)^2 := by
      have hc : q*(q-1) = (q-1)^2 + (q-1) := by
        calc
          q*(q-1) = ((q-1)+1)*(q-1) := congrArg (fun n => n*(q-1)) eq1.symm
          _ = _ := by ring
      have hpos : 0 < (q-1)^2 := Nat.pow_pos (by omega)
      rw [hc] at num
      omega
    exact ⟨lt.le,fun h => (lt.ne h).elim,fun ⟨z,ex⟩ => (hall ⟨z,ex.1⟩).elim⟩

end PEqualNP.Outside.L_lib_3066

theorem PEqualNP.Outside.L_lib_3066 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ p q : Nat, 3 ≤ q → q < p →
  let Table := Fin q → Fin p → Fin q
  let usable := fun (T : Table) (x : Fin p) =>
    ∃ a d : Fin q, (∀ y, T a y = T a x → y=x) ∧ ∀ y, T d y ≠ T a x
  let count := fun (T : Table) => ((Finset.univ : Finset (Fin p)).filter (usable T)).card
  (∀ k : Nat, (∃ T : Table, k ≤ count T) ↔ k ≤ min p ((q-1)^2)) ∧
  ∀ T : Table, count T = (q-1)^2 ↔
    ∃ z : Fin q, (∀ a, ∃ x, T a x = z) ∧
      (∀ b : Fin q, b ≠ z → ∃! a : Fin q, ∀ x, T a x ≠ b) ∧
      (∀ (a b : Fin q), b ≠ z → (∃ x, T a x = b) → ∃! x : Fin p, T a x = b) ∧
      ∀ (a c : Fin q) (x : Fin p), T a x ≠ z → T c x ≠ z → a=c) := by
  classical
  dsimp only
  intro p q hq hpq
  change (∀ k, (∃ T : PEqualNP.Outside.L_lib_3066.Table p q, k ≤ (PEqualNP.Outside.L_lib_3066.U T).card) ↔ _) ∧ _
  constructor
  · intro k
    constructor
    · rintro ⟨T,hT⟩
      exact le_min (hT.trans (by simpa using (PEqualNP.Outside.L_lib_3066.U T).card_le_univ))
        (hT.trans (PEqualNP.Outside.L_lib_3066.analyze hq hpq T).1)
    · intro hk
      exact PEqualNP.Outside.L_lib_3066.attain hq k (le_min_iff.mp hk).1 (le_min_iff.mp hk).2
  · intro T
    exact (PEqualNP.Outside.L_lib_3066.analyze hq hpq T).2
