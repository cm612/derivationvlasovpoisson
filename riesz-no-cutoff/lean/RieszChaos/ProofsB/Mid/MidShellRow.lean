module

public import RieszChaos.ProofsB.Mid.MidDerivativeShellCover

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Integrate the closed-annulus singular shell weight under any
finite law with a sharp one-time ball estimate (possibly intersected
with an additional measurable velocity restriction). At p=3 only the
shell count enters; no fixed N power is lost. -/
theorem mid_shell_row_of_visit {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (R : X→ℝ) (hRm : Measurable R) (hR0 : ∀ x,0≤R x) (E : Set X) (hE : MeasurableSet E)
    {B c p M : ℝ} (hc : 0<c) (hcB : c≤B) (hp : 0≤p) (hp3 : p≤3) (hM : 0≤M)
    (hvisit : ∀ a : ℝ,0<a→μ.real ({x | R x≤a}∩E)≤M*a^3) :
    let F (x : X) := E.indicator (fun x=>if c≤R x ∧ R x≤2*B then (R x)^(-p) else 0) x
    Integrable F μ ∧ ∫ x,F x ∂μ≤M*(2:ℝ)^p*(shellJ B (c/2):ℝ)*(2*B)^(3-p) := by
  intro F
  have hB : 0<B := hc.trans_le hcB
  let J := Finset.range (shellJ B (c/2))
  let a (j : ℕ) := shellA B j
  let G (j : ℕ) (x : X) := ({x | R x≤a j}∩E).indicator (fun _=>(a j/2)^(-p)) x
  have hGm (j : ℕ) : Measurable (G j) := measurable_const.indicator ((measurableSet_le hRm measurable_const).inter hE)
  have hG0 (j : ℕ) (x : X) : 0≤G j x := by unfold G; exact indicator_nonneg (fun _ _=>by positivity [shellA_pos hB j]) _
  have hGI (j : ℕ) : Integrable (G j) μ :=
    (integrable_const ((a j/2)^(-p))).mono' (hGm j).aestronglyMeasurable
      (ae_of_all _ fun x=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (hG0 j x)]
        by_cases h : x∈({x | R x≤a j}∩E)
        · simp [G,h]
        · simp [G,h]; positivity [shellA_pos hB j])
  have hpow : Continuous (fun t : ℝ=>(max c t)^(-p)) :=
    (continuous_const.max continuous_id).rpow_const (fun t=>Or.inl (ne_of_gt (hc.trans_le (le_max_left _ _))))
  have hm : Measurable (fun x=>if c≤R x ∧ R x≤2*B then (max c (R x))^(-p) else 0) :=
    (hpow.measurable.comp hRm).ite ((measurableSet_le measurable_const hRm).inter (measurableSet_le hRm measurable_const)) measurable_const
  have he : F=E.indicator (fun x=>if c≤R x ∧ R x≤2*B then (max c (R x))^(-p) else 0) := by
    unfold F
    congr 1
    funext x
    by_cases hx : x∈E
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      by_cases h : c≤R x ∧ R x≤2*B
      · simp [h,max_eq_right h.1]
      · simp [h]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx]
  have hFm : Measurable F := he ▸ hm.indicator hE
  have hF0 (x : X) : 0≤F x := by
    unfold F
    exact indicator_nonneg (fun x _=>by split_ifs <;> positivity [hR0 x]) _
  have hFle (x : X) : F x≤∑ j∈J,G j x := by
    by_cases h : x∈E
    · have H := mid_closed_annulus_power_le_shell hc hcB hp (r:=R x)
      unfold F
      rw [indicator_of_mem h]
      refine H.trans_eq ?_
      refine Finset.sum_congr rfl (fun j _=>?_ )
      by_cases hj : R x≤a j <;> simp [G,J,a,h,hj,Set.indicator]
    · unfold F
      rw [indicator_of_notMem h]
      exact Finset.sum_nonneg (fun j _=>hG0 j x)
  have hS : Integrable (fun x=>∑ j∈J,G j x) μ := integrable_finsetSum J (fun j _=>hGI j)
  have hFI : Integrable F μ := hS.mono' hFm.aestronglyMeasurable (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (hF0 x)]; exact hFle x)
  refine ⟨hFI,?_⟩
  have H := integral_mono hFI hS hFle
  rw [integral_finsetSum J (fun j _=>hGI j)] at H
  have hrow (j : ℕ) : ∫ x,G j x ∂μ≤M*(2:ℝ)^p*(2*B)^(3-p) := by
    have haj : 0<a j := shellA_pos hB j
    have hajB : a j≤2*B := shellA_le_twoB hB j
    unfold G
    rw [integral_indicator ((measurableSet_le hRm measurable_const).inter hE),setIntegral_const,smul_eq_mul]
    have H' := mul_le_mul_of_nonneg_right (hvisit (a j) haj) (Real.rpow_nonneg (show 0≤a j/2 by positivity) (-p))
    refine H'.trans ?_
    have he : (a j/2)^(-p)=(2:ℝ)^p*(a j)^(-p) := by
      rw [Real.div_rpow haj.le (by norm_num : 0≤(2:ℝ)),Real.rpow_neg (by norm_num : 0≤(2:ℝ)),div_inv_eq_mul,mul_comm]
    rw [he,←Real.rpow_natCast (a j) 3]
    calc M*(a j)^(3:ℝ)*((2:ℝ)^p*(a j)^(-p))=M*(2:ℝ)^p*((a j)^(3:ℝ)*(a j)^(-p)) := by ring
      _ = M*(2:ℝ)^p*(a j)^(3-p) := by rw [←Real.rpow_add haj]; congr 1
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow haj.le hajB (by linarith)) (by positivity)
  refine H.trans ((Finset.sum_le_sum (fun j (_ : j∈J)=>hrow j)).trans_eq ?_)
  simp only [sum_const,nsmul_eq_mul,J,card_range]
  ring

end RieszChaos.ProofsB
