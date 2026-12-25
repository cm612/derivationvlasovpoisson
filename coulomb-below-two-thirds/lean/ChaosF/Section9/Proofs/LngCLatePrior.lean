module

public import ChaosF.Section9.Proofs.LngBMembers
public import ChaosF.Section9.Proofs.LngCTargetPrior

/-! # Earliest ordinary predecessor of a late source (L10718–10778) -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries sc)
open S9 Set Classical

variable {N : ℕ} {P : Pm} {D : Block N} {H : Entries N}

/-- The three launch witnesses of the source test. -/
def lngC_LateWitness (P : Pm) (D : Block N) (l : Fin N) : Prop :=
  ∃ j ∉ D.O, j ≠ l ∧
    ((Sec D j ∧ Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) l j) ∨
      (¬ Sec D j ∧ Meets D (P.Lv N * sc (xT + xDd) N) (P.Lv N * sc xVd N) l j) ∨
      (¬ Sec D j ∧ Meets D (P.Lv N * sc (xT + xD) N) (P.Lv N * sc xVd N) l j ∧
        ∃ k ∉ D.O, k ≠ l ∧ k ≠ j ∧ Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) j k))

def lngC_LatePrior (D : Block N) (H : Entries N) (l j : Fin N) : Prop :=
  j ≠ l ∧ ∃ u ∈ Ico 0 (att D H (sc xDd N) l), j ∉ cur D H u ∧
    D.r u l j ≤ sc xb N ∧ D.w u l j ≤ 2 * sc xVd N

def lngC_LateReached (D : Block N) (H : Entries N) (t : ℝ) (l : Fin N) : Prop :=
  l ∉ D.O ∧ ¬ Sec D l ∧ ∃ v ∈ Icc 0 t, v ≤ entry D H l ∧ att D H (sc xDd N) l < v

def lngC_LateEdge (P : Pm) (D : Block N) (H : Entries N) (l j : Fin N) : Prop :=
  lngC_LatePrior D H l j ∧ Meets D (P.Lv N * sc (xT + xD) N) (P.Lv N * sc xVd N) l j ∧
    Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) l j

def lngC_LateSlow (P : Pm) (D : Block N) (H : Entries N) : Prop :=
  ∀ l j, lngC_LateReached D H D.tf l → lngC_LatePrior D H l j →
    j ∉ D.O ∧ Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) l j ∧
    (¬ Sec D j → lngC_LateEdge P D H l j ∧
      ((∃ u ∈ Ico 0 (att D H (sc xDd N) l), j ∉ cur D H u ∧
        D.r u l j ≤ sc xb N ∧ D.w u l j ≤ 2 * sc xVd N ∧ u ≤ att D H (sc xDd N) j) →
         Meets D (P.Lv N * sc (xT + xDd) N) (P.Lv N * sc xVd N) l j))

theorem lngC_late_prior (hslow : lngC_LateSlow P D H) {t : ℝ} (ht : t ≤ D.tf)
    {l : Fin N} (hl : lngC_LateReached D H t l) (hw : ¬ lngC_LateWitness P D l) :
    ∃ j, lngC_LateReached D H t j ∧ (j = l ∨ lngC_LateEdge P D H l j) ∧
      ∀ k, ¬ lngC_LatePrior D H j k := by
  have lift {i : Fin N} (h : lngC_LateReached D H t i) : lngC_LateReached D H D.tf i := by
    obtain ⟨ho, hs, v, hv, he, ha⟩ := h
    exact ⟨ho, hs, v, ⟨hv.1,hv.2.trans ht⟩, he, ha⟩
  by_cases h : ∃ j, lngC_LatePrior D H l j
  · obtain ⟨j,hj⟩ := h
    obtain ⟨hjo,hmeet,hmain⟩ := hslow _ _ (lift hl) hj
    have hjs : ¬ Sec D j := fun hs => hw ⟨j,hjo,hj.1,Or.inl ⟨hs,hmeet⟩⟩
    obtain ⟨hedge,hd⟩ := hmain hjs
    have hnot : ¬ Meets D (P.Lv N * sc (xT+xDd) N) (P.Lv N * sc xVd N) l j :=
      fun h => hw ⟨j,hjo,hj.1,Or.inr (Or.inl ⟨hjs,h⟩)⟩
    obtain ⟨_,_,v,hv,_,ha⟩ := hl
    obtain ⟨u,hu,hcu,hr,hs⟩ := hj.2
    have hau : att D H (sc xDd N) j < u :=
      lt_of_not_ge fun h => hnot (hd ⟨u,hu,hcu,hr,hs,h⟩)
    have huv := hu.2.trans ha
    have hu' : u ∈ Icc 0 D.tf := ⟨hu.1,(huv.le.trans hv.2).trans ht⟩
    have hej : u < entry D H j := lt_of_not_ge fun h => hcu ((lngB_mem_cur D H j hu').mpr h)
    have hj' : lngC_LateReached D H t j :=
      ⟨hjo,hjs,u,⟨hu.1,huv.le.trans hv.2⟩,hej.le,hau⟩
    refine ⟨j,hj',Or.inr hedge,?_⟩
    intro k hk
    by_cases hkl : k = l
    · subst k
      obtain ⟨s,hs',_,hr',hw'⟩ := hk.2
      have hsu := hs'.2.trans hau
      have hsI : s ∈ Icc 0 D.tf := ⟨hs'.1,hsu.le.trans hu'.2⟩
      have hc : j ∉ cur D H s := fun h => (hsu.trans hej).not_ge ((lngB_mem_cur D H j hsI).mp h)
      exact hnot (hd ⟨s,⟨hs'.1,hsu.trans hu.2⟩,hc,
        (show D.r s l j = D.r s j l from norm_sub_rev _ _).trans_le hr',
        (show D.w s l j = D.w s j l from norm_sub_rev _ _).trans_le hw',hs'.2.le⟩)
    obtain ⟨hko,hkm,_⟩ := hslow j k (lift hj') hk
    exact hw ⟨j,hjo,hj.1,Or.inr (Or.inr ⟨hjs,hedge.2.1,k,hko,hkl,hk.1,hkm⟩)⟩
  exact ⟨l,hl,Or.inl rfl,fun k hk => h ⟨k,hk⟩⟩

end ChaosF.Proofs
