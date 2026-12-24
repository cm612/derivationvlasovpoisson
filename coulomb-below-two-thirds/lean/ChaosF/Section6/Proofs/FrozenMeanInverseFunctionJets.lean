module
public import ChaosF.Section6.Proofs.FrozenMeanInverseJets
public import ChaosF.Section6.Proofs.FrozenMeanOpenJets

@[expose] public section
namespace ChaosF.S6
open Set Filter Metric
open scoped Topology

/-- Inversion of an operator is smooth on the open unit ball about the identity. -/
theorem frozen_operator_inverse_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (n : WithTop ENat) :
    ContDiffOn ℝ n (ContinuousLinearMap.inverse : (X →L[ℝ] X) → X →L[ℝ] X)
      (ball (ContinuousLinearMap.id ℝ X) 1) := by
  intro A hA
  have hnear : ‖A-ContinuousLinearMap.id ℝ X‖ < 1 := by
    simpa only [mem_ball,dist_eq_norm] using hA
  have hlow (z : X) : (1-‖A-ContinuousLinearMap.id ℝ X‖)*‖z‖ ≤ ‖A z‖ := by
    have h := (A-ContinuousLinearMap.id ℝ X).le_opNorm z
    change ‖A z-z‖ ≤ _ at h
    have hh := norm_sub_le (A z) (A z-z)
    rw [sub_sub_cancel] at hh
    linarith
  have hInj : Function.Injective A := by
    intro a b he
    have hzero : A (a-b) = 0 := by rw [map_sub,he,sub_self]
    have h := hlow (a-b)
    rw [hzero,norm_zero] at h
    have hnorm : ‖a-b‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h (sub_pos.mpr hnear)) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hSurj : Function.Surjective A := LinearMap.injective_iff_surjective.mp hInj
  let e := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hInj) (LinearMap.range_eq_top.mpr hSurj)
  have he : (e : X →L[ℝ] X) = A := ContinuousLinearEquiv.coe_ofBijective ..
  exact (he ▸ contDiffAt_map_inverse e).contDiffWithinAt

/-- Uniform bounds through order n for a smooth inverse with the
near-identity derivative relation. The constants are independent of
the domains and of the zeroth-order values of either map. -/
theorem frozen_inverse_function_jet_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (n : ℕ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (φ g : X → X) (U V : Set X), IsOpen U → IsOpen V →
      ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) φ U →
      ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) g V →
      Set.MapsTo g V U →
      (∀ y ∈ V, ‖fderiv ℝ φ (g y)-ContinuousLinearMap.id ℝ X‖ ≤ 1/2) →
      (∀ y ∈ V, fderiv ℝ g y = ContinuousLinearMap.inverse (fderiv ℝ φ (g y))) →
      (∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j φ x‖ ≤ M) →
      ∀ y ∈ V, ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j g y‖ ≤ C := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro φ g U V hU hV hφ hg hgU hnear hRel hφD y hy j hj hjn
    omega
  | succ n ih =>
    obtain ⟨C,hC,hih⟩ := ih
    obtain ⟨K,hK,hKinv⟩ := frozen_operator_inverse_jet_bound (X:=X) n
    let L := ((n+1).factorial : ℝ)*M*C^(n+1)
    have hfac : (1:ℝ) ≤ ((n+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
    have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hfac hM) (one_le_pow₀ hC)
    refine ⟨max C (n.factorial*K*L^n),hC.trans (le_max_left _ _),?_⟩
    intro φ g U V hU hV hφ hg hgU hnear hRel hφD y hy j hj hjn
    have hprev := hih φ g U V hU hV hφ hg hgU hnear hRel
      (fun x hx k hk hkn => hφD x hx k hk (by omega)) y hy
    by_cases hj' : j ≤ n
    · exact (hprev j hj hj').trans (le_max_left _ _)
    have hjeq : j = n+1 := by omega
    subst j
    let A (z : X) := fderiv ℝ φ (g z)
    let W := ball (ContinuousLinearMap.id ℝ X) 1
    have hW : IsOpen W := isOpen_ball
    have hDφ : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fderiv ℝ φ) U :=
      hφ.fderiv_of_isOpen hU (by simp [← WithTop.coe_add])
    have hA : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) A V := hDφ.comp hg hgU
    have hAW : MapsTo A V W := by
      intro z hz
      change dist (A z) (ContinuousLinearMap.id ℝ X) < 1
      rw [dist_eq_norm]
      exact (hnear z hz).trans_lt (by norm_num)
    have hAj (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
        ‖iteratedFDeriv ℝ k A y‖ ≤ L^k := by
      have h := frozen_norm_comp_on_open hV hU g (fderiv ℝ φ) ((⊤ : ENat) : WithTop ENat)
        hg hDφ hgU y hy k (by simp) M C
        (fun i hi => by
          rw [norm_iteratedFDeriv_fderiv]
          exact hφD (g y) (hgU hy) (i+1) (by omega) (by omega))
        (fun i hi hik => (hprev i hi (by omega)).trans (le_self_pow₀ hC (by omega)))
      refine h.trans ((?_ : (k.factorial : ℝ)*M*C^k ≤ L).trans (le_self_pow₀ hL (by omega)))
      unfold L
      gcongr <;> omega
    have hInv := frozen_operator_inverse_contDiffOn (X:=X) ((⊤ : ENat) : WithTop ENat)
    have hcomp := frozen_norm_comp_on_open hV hW A ContinuousLinearMap.inverse
      ((⊤ : ENat) : WithTop ENat) hA hInv hAW y hy n (by simp) K L
      (hKinv (A y) (hnear y hy)) hAj
    have heq : fderiv ℝ g =ᶠ[𝓝 y] (ContinuousLinearMap.inverse ∘ A) := by
      filter_upwards [hV.mem_nhds hy] with z hz
      exact hRel z hz
    have hcongr := ((heq.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds)
    rw [← norm_iteratedFDeriv_fderiv, hcongr]
    exact hcomp.trans (le_max_right _ _)

end ChaosF.S6
