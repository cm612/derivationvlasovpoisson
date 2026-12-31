module

public import RieszChaos.ProofsB.SignCore.SgmB2

/-! A4 part 1: derivatives of a product of block factors along a list of coordinates. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos.ProofsB

variable {r : ℕ}

lemma sgmb_dh_smooth {h : SgmX r → ℝ} (hsm : ContDiff ℝ (⊤ : ℕ∞) h) (v : SgmX r) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ h y v) :=
  (hsm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

lemma sgmb_fderiv_inv {h : SgmX r → ℝ} {w : SgmX r} (hinv : ∀ z, h (z + w) = h z)
    (y : SgmX r) : fderiv ℝ h (y + w) = fderiv ℝ h y := by
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := h) (x := y) w
  have h2 : (fun t => h (t + w)) = h := funext fun z => hinv z
  rw [h2] at h1
  exact h1.symm

lemma sgmb_diff_prod (s : Finset (Fin r)) (f : Fin r → SgmX r → ℝ)
    (hf : ∀ i, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun y => ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a).mul ih

lemma sgmb_foldr (h : Fin r → SgmX r → ℝ) (c : Fin r → SgmK)
    (hsm : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (h e))
    (hdep : ∀ e (y z : SgmX r), (∀ k, y (e, k) = z (e, k)) → h e y = h e z) :
    ∀ L : List (Fin r × SgmK), (∀ p ∈ L, p.2 = c p.1) → (L.map Prod.fst).Nodup →
      ∀ y : SgmX r, (L.foldr sgqPd (fun y => ∏ e, h e y)) y =
        ∏ e, (if e ∈ L.map Prod.fst then fderiv ℝ (h e) y (Pi.single (e, c e) 1) else h e y) := by
  intro L
  induction L with
  | nil => intro _ _ y; simp
  | cons p L ih =>
    intro hL hnd y
    obtain ⟨e0, k0⟩ := p
    have hk : k0 = c e0 := hL _ (List.mem_cons_self)
    subst hk
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨he0, hnd'⟩ := hnd
    set S := L.map Prod.fst with hS
    set F : Fin r → SgmX r → ℝ :=
      fun e y => if e ∈ S then fderiv ℝ (h e) y (Pi.single (e, c e) 1) else h e y with hF
    set v0 : SgmX r := Pi.single (e0, c e0) 1 with hv0
    have ih' := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp)) hnd'
    have hfun : L.foldr sgqPd (fun y => ∏ e, h e y) = fun y => ∏ e, F e y := funext ih'
    show fderiv ℝ (L.foldr sgqPd (fun y => ∏ e, h e y)) y v0 = _
    rw [hfun]
    set P : SgmX r → ℝ := fun y => ∏ e ∈ Finset.univ.erase e0, F e y with hP
    have hprod : ∀ y, ∏ e, F e y = h e0 y * P y := by
      intro y
      rw [← Finset.mul_prod_erase Finset.univ (fun e => F e y) (Finset.mem_univ e0)]
      simp [hF, he0, hP]
    have hrhs : ∀ y, ∏ e, (if e ∈ ((e0, c e0) :: L).map Prod.fst then
        fderiv ℝ (h e) y (Pi.single (e, c e) 1) else h e y) =
        fderiv ℝ (h e0) y v0 * P y := by
      intro y
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e0)]
      simp only [List.map_cons, List.mem_cons, true_or, if_true, hv0]
      congr 1
      apply Finset.prod_congr rfl
      intro e he
      have hne : e ≠ e0 := Finset.ne_of_mem_erase he
      simp only [hP, hF, hS, List.map_cons, List.mem_cons, hne, false_or]
    have hFd : ∀ e, Differentiable ℝ (F e) := by
      intro e
      by_cases hm : e ∈ S
      · have hEq : F e = fun y => fderiv ℝ (h e) y (Pi.single (e, c e) 1) := by
          funext y; simp [hF, hm]
        rw [hEq]
        exact fun y => (sgmb_dh_smooth (hsm e) _).differentiable (by simp) y
      · have hEq : F e = h e := by funext y; simp [hF, hm]
        rw [hEq]
        exact (hsm e).differentiable (by simp)
    have hPd : DifferentiableAt ℝ P y := (sgmb_diff_prod (Finset.univ.erase e0) F hFd) y
    have hPinv : ∀ t : ℝ, P (y + t • v0) = P y := by
      intro t
      simp only [hP]
      apply Finset.prod_congr rfl
      intro e he
      have hne : e ≠ e0 := Finset.ne_of_mem_erase he
      have hag : ∀ z : SgmX r, ∀ k, (z + t • v0) (e, k) = z (e, k) := by
        intro z k
        simp [hv0, Pi.single_apply, hne]
      have hinv : ∀ z : SgmX r, h e (z + t • v0) = h e z :=
        fun z => hdep e _ z (hag z)
      by_cases hm : e ∈ S
      · simp only [hF, hm, if_true]
        rw [sgmb_fderiv_inv (fun z => hinv z) y]
      · simp only [hF, hm, if_false]
        exact hinv y
    have hPder : fderiv ℝ P y v0 = 0 := by
      have hline : HasDerivAt (fun t : ℝ => y + t • v0) v0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v0).const_add y
      have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (l := P)
        (f := fun t : ℝ => y + t • v0) (x := 0) hPd.hasFDerivAt hline (by simp)
      have hfunc : (P ∘ fun t : ℝ => y + t • v0) = fun _ => P y :=
        funext fun t => hPinv t
      rw [hfunc] at hcomp
      exact hcomp.unique (hasDerivAt_const (0 : ℝ) (P y))
    have hdh : HasFDerivAt (h e0) (fderiv ℝ (h e0) y) y :=
      ((hsm e0).differentiable (by simp) y).hasFDerivAt
    have hmul : HasFDerivAt (fun y => h e0 y * P y)
        (h e0 y • fderiv ℝ P y + P y • fderiv ℝ (h e0) y) y := hdh.mul hPd.hasFDerivAt
    have hfun2 : (fun y => ∏ e, F e y) = fun y => h e0 y * P y := funext hprod
    rw [hfun2, hmul.fderiv, hrhs y]
    simp [hPder, smul_eq_mul]
    ring

end RieszChaos.ProofsB
