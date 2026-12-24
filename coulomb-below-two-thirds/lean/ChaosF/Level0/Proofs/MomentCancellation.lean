module

public import ChaosF.MathlibImports
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory
open scoped ENNReal
local notation "X" => EuclideanSpace ℝ (Fin 3)

private theorem mc_taylor_bound (m : ℕ) {ρ B : ℝ} (hρ : 0<ρ)
    (f : X→ℝ) (hf : ContDiffOn ℝ m f (closedBall 0 ρ))
    (hB : ∀ x∈closedBall (0:X) ρ, ‖iteratedFDerivWithin ℝ m f (closedBall 0 ρ) x‖≤B)
    (x : X) (hx : ‖x‖≤ρ) :
    |f x - ∑ j ∈ Finset.range m, (j.factorial:ℝ)⁻¹ *
      iteratedFDerivWithin ℝ j f (closedBall 0 ρ) 0 (fun _=>x)| ≤ B*ρ^m := by
  have hB0 : 0≤B := (norm_nonneg _).trans (hB 0 (by simp [hρ.le]))
  cases m with
  | zero =>
    have hx' : x∈closedBall (0:X) ρ := by simpa [mem_closedBall,dist_zero_right] using hx
    have h := hB x hx'
    rw [norm_iteratedFDerivWithin_zero] at h
    simpa [Real.norm_eq_abs] using h
  | succ n =>
    let L : ℝ→L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight x
    have hL (t : ℝ) : L t = t • x := rfl
    let I := Icc (0:ℝ) 1
    let S := closedBall (0:X) ρ
    have hmap : I ⊆ L ⁻¹' S := by
      intro t ht
      have ht' : t ∈ Icc (0:ℝ) 1 := ht
      rw [mem_preimage,hL,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht'.1]
      exact (mul_le_of_le_one_left (norm_nonneg x) ht'.2).trans hx
    have huS : UniqueDiffOn ℝ S := uniqueDiffOn_convex (convex_closedBall _ _) ⟨0,by
      apply (isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall)
      exact mem_ball_self hρ⟩
    have huI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
    have htaylor := ((hf.ftaylorSeriesWithin huS).compContinuousLinearMap L).mono hmap
    have hder (j : ℕ) (hj : j≤n+1) (t : ℝ) (ht : t∈I) :
        iteratedDerivWithin j (f ∘ L) I t =
          iteratedFDerivWithin ℝ j f S (t • x) (fun _=>x) := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        ←htaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hj) huI ht]
      simp [hL,ftaylorSeriesWithin,S]
    have hfc : ContDiffOn ℝ (↑(n+1 : ℕ)) (f ∘ L) I := (hf.comp_continuousLinearMap L).mono hmap
    have hC (t : ℝ) (ht : t ∈ I) : ‖iteratedDerivWithin (n+1) (f ∘ L) I t‖ ≤ B*ρ^(n+1) := by
      rw [hder _ le_rfl t ht]
      have hh : t • x ∈ S := by simpa [hL] using hmap ht
      calc
        _ ≤ ‖iteratedFDerivWithin ℝ (n+1) f S (t • x)‖ * ‖x‖^(n+1) := by
          simpa using (iteratedFDerivWithin ℝ (n+1) f S (t • x)).le_opNorm (fun _=>x)
        _ ≤ _ := by gcongr; exact hB _ hh
    have ht := taylor_mean_remainder_bound hfc (show (1:ℝ)∈I by norm_num [I]) hC
    rw [taylor_within_apply] at ht
    have hpoly : (∑ j ∈ Finset.range (n+1), ((j.factorial:ℝ)⁻¹ * ((1:ℝ)-0)^j) •
        iteratedDerivWithin j (f ∘ L) I 0) =
        ∑ j ∈ Finset.range (n+1), (j.factorial:ℝ)⁻¹ *
          iteratedFDerivWithin ℝ j f S 0 (fun _=>x) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hder j (by have := Finset.mem_range.mp hj; omega : j≤n+1) 0 (by norm_num [I])]
      simp
    rw [hpoly] at ht
    simp only [Function.comp_apply,hL,one_smul,sub_zero,one_pow,mul_one,Real.norm_eq_abs] at ht
    refine ht.trans ?_
    apply div_le_self (by positivity)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)

private theorem mc_integrable_term {ρ : ℝ} (hρ : 0<ρ) (D : X→X) (hDi : Integrable D)
    (hsupp : ∀ x, ρ<‖x‖→D x=0) (j : ℕ)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j=>X) ℝ) :
    Integrable (fun x=>L (fun _=>x) • D x) := by
  let S := closedBall (0:X) ρ
  let f := fun x : X=>L (fun _=>x)
  have hfm : Measurable f := (show Continuous f by unfold f; fun_prop).measurable
  let g := S.indicator f
  have hgm : Measurable g := hfm.indicator isClosed_closedBall.measurableSet
  have hb (x : X) : ‖g x‖≤‖L‖*ρ^j := by
    by_cases hx : x∈S
    · rw [show g=S.indicator f from rfl,Set.indicator_of_mem hx]
      have hx' : ‖x‖≤ρ := by simpa [S,mem_closedBall,dist_zero_right] using hx
      calc
        _ ≤ ‖L‖*‖x‖^j := by simpa [f] using L.le_opNorm (fun _=>x)
        _ ≤ _ := by gcongr
    · rw [show g=S.indicator f from rfl,Set.indicator_of_notMem hx,norm_zero]
      positivity
  have hi := hDi.bdd_smul (‖L‖*ρ^j) hgm.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  refine hi.congr (Filter.Eventually.of_forall ?_)
  intro x
  by_cases hx : x∈S
  · simp [g,Set.indicator_of_mem hx,f]
  · have hx' : ρ<‖x‖ := by simpa [S,mem_closedBall,dist_zero_right,not_le] using hx
    simp [hsupp x hx']

theorem moment_cancellation_proof (m : ℕ) {ρ R Cπ CD η : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (D : X → X) (hDi : Integrable D)
    (hsupp : ∀ x, ρ < ‖x‖ → D x = 0) (hDn : ∫ x, ‖D x‖ ≤ CD * ρ)
    (hmom : ∀ j < m, ∀ L : ContinuousMultilinearMap ℝ (fun _ : Fin j => X) ℝ,
      ∫ x, L (fun _ => x) • D x = 0)
    (π₁ π₂ : X → ℝ) (h1 : ContDiffOn ℝ m π₁ (closedBall 0 ρ))
    (h1b : ∀ x ∈ closedBall (0 : X) ρ,
      ‖iteratedFDerivWithin ℝ m π₁ (closedBall 0 ρ) x‖ ≤ Cπ * R ^ (-(3 : ℝ) - m))
    (h2b : ∀ x ∈ closedBall (0 : X) ρ, |π₂ x| ≤ Cπ * R ^ (-(3 : ℝ)) * η) :
    ‖∫ x, (π₁ x + π₂ x) • D x‖ ≤ CD * ρ * Cπ * R ^ (-(3 : ℝ)) * ((ρ / R) ^ m + η) := by
  let S := closedBall (0:X) ρ
  let L := fun j=>iteratedFDerivWithin ℝ j π₁ S 0
  let P := fun x : X=>∑ j ∈ Finset.range m,(j.factorial:ℝ)⁻¹*L j (fun _=>x)
  let B := Cπ * R ^ (-(3:ℝ)-m)
  let A := B*ρ^m + Cπ*R^(-(3:ℝ))*η
  have h0S : (0:X)∈S := by simp [S,hρ.le]
  have hB : 0≤B := (norm_nonneg _).trans (h1b 0 h0S)
  have hA : 0≤A := by
    have hh := (abs_nonneg _).trans (h2b 0 h0S)
    dsimp [A]
    positivity
  have heq : A=Cπ*R^(-(3:ℝ))*((ρ/R)^m+η) := by
    dsimp [A,B]
    rw [Real.rpow_sub hR,Real.rpow_natCast,div_pow]
    ring
  have hCD : 0≤CD*ρ := (integral_nonneg fun x=>norm_nonneg _).trans hDn
  have hpi (j : ℕ) : Integrable (fun x=>((j.factorial:ℝ)⁻¹ * L j (fun _=>x)) • D x) := by
    simpa only [mul_smul] using (mc_integrable_term hρ D hDi hsupp j (L j)).fun_smul ((j.factorial:ℝ)⁻¹)
  have hPsum : (fun x=>P x • D x) = fun x=>∑ j∈Finset.range m, ((j.factorial:ℝ)⁻¹*L j (fun _=>x)) • D x := by
    funext x
    simp [P,Finset.sum_smul]
  have hPi : Integrable (fun x=>P x•D x) := by rw [hPsum]; exact integrable_finsetSum _ (fun j _=>hpi j)
  have hP0 : ∫ x,P x•D x=0 := by
    rw [hPsum,integral_finsetSum _ (fun j _=>hpi j)]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [mul_smul,integral_smul,hmom j (Finset.mem_range.mp hj) (L j),smul_zero]
  by_cases hi : Integrable (fun x=>(π₁ x+π₂ x)•D x)
  · have hdiff : Integrable (fun x=>(π₁ x+π₂ x-P x)•D x) := by
      exact (hi.sub hPi).congr (Filter.Eventually.of_forall (fun x=>by change (π₁ x+π₂ x)•D x-P x•D x = (π₁ x+π₂ x-P x)•D x; rw [sub_smul]))
    have hp (x : X) : ‖(π₁ x+π₂ x-P x)•D x‖≤A*‖D x‖ := by
      by_cases hx : ‖x‖≤ρ
      · have hxS : x∈S := by simpa [S,mem_closedBall,dist_zero_right] using hx
        have hb := mc_taylor_bound m hρ π₁ h1 h1b x hx
        have h2 := h2b x hxS
        have htri := abs_add_le (π₁ x-P x) (π₂ x)
        rw [norm_smul,Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have he : π₁ x+π₂ x-P x=(π₁ x-P x)+π₂ x := by ring
        rw [he]
        exact htri.trans (add_le_add hb h2)
      · simp [hsupp x (lt_of_not_ge hx)]
    have hEq : (∫ x,(π₁ x+π₂ x-P x)•D x) = ∫ x,(π₁ x+π₂ x)•D x := by
      simp only [sub_smul,integral_sub hi hPi,hP0,sub_zero]
    rw [←hEq]
    calc
      _ ≤ ∫ x, A*‖D x‖ := (norm_integral_le_integral_norm _).trans
        (integral_mono hdiff.norm (hDi.norm.const_mul A) hp)
      _ = A*∫ x,‖D x‖ := integral_const_mul A _
      _ ≤ A*(CD*ρ) := mul_le_mul_of_nonneg_left hDn hA
      _ = _ := by rw [heq]; ring
  · rw [integral_undef hi,norm_zero]
    have h := mul_nonneg hCD hA
    rw [heq] at h; simpa only [mul_assoc] using h

end ChaosF.Proofs
