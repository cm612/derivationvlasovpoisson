module
public import RepulsiveChaos.Likelihood.Outer.ExteriorSlices
public import RepulsiveChaos.Likelihood.Outer.ExteriorMiddleIntegral

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
/-- Uniform score integral and cap for an arbitrary bounded odd continuous
kernel along the actual trajectory. -/
theorem outer_actual_score_cap {δ σ T pad Cdata cdata : ℝ}
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cdata cdata f)
    {N : ℕ} (hN : 1 ≤ N) (hσ : 0 < σ) (hσ' : σ < 1)
    (K : Pos → Pos) (hKc : Continuous K) (hKo : ∀ x, K (-x) = -K x)
    {M : ℝ} (hM : 0 ≤ M) (hKb : ∀ x, ‖K x‖ ≤ M) (Z : Config N) :
    ∀ s ∈ Icc 0 T,
      IntegrableOn (fun u => scoreSum f K u (particleFlow δ σ u Z)) (Icc 0 s) volume ∧
      ∀ u ∈ Icc 0 s, |scoreSum f K u (particleFlow δ σ u Z)| ≤ (N:ℝ)^2*(8*Cdata*M) := by
  let F : ℝ → ℝ := fun u => scoreSum f K u (particleFlow δ σ u Z)
  let J : ℝ × Config N → ℝ := fun q => scoreSum f K (tpClamp T q.1) q.2
  let Q : ℝ → ℝ × Config N := fun u => (u,particleFlow δ σ u Z)
  let V : ℝ → ℝ := J ∘ Q
  have hFjoint : Continuous J :=
    outer_score_joint (K:=K) hf hKc hKo hM hKb N
  have hflow := particleFlow_facts (δ:=δ) hN hσ hσ'
  have hpath : Measurable Q :=
    measurable_id.prodMk (hflow.1.comp (measurable_id.prodMk measurable_const))
  have hVm : Measurable V := hFjoint.measurable.comp hpath
  intro s hs
  have hb (u : ℝ) (hu : u ∈ Icc 0 s) : |F u| ≤ (N:ℝ)^2*(8*Cdata*M) :=
    outer_score_sum_cap (K:=K) hf hKc hKo hM hKb (stop_padded hf ⟨hu.1,hu.2.trans hs.2⟩) hN _
  have he (u : ℝ) (hu : u ∈ Icc 0 s) : V u = F u := by
    have huT : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans hs.2⟩
    simp only [V,J,Q,F,Function.comp_def,tpClamp_of_mem huT]
  have hI : IntegrableOn F (Icc 0 s) volume := outer_integrable_on_cap (s:=s)
    (M:=(N:ℝ)^2*(8*Cdata*M)) F V hVm he hb
  exact ⟨hI,hb⟩

/-- Deterministic integration of a score bounded by a likelihood envelope
outside a set of exponentially small length. -/
theorem outer_envelope_integral {δ σ T pad Cdata cdata B C : ℝ}
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cdata cdata f)
    {N : ℕ} (hN : 1 ≤ N) (hσ : 0 < σ) (hσ' : σ < 1)
    (hB : 0 < B) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hC : 0 ≤ C)
    (Z : Config N) (A : Set ℝ) (hA : MeasurableSet A)
    (hvol : volume A ≤ ENNReal.ofReal (Real.exp (-likelihoodScale δ N)))
    (F : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hFI : IntegrableOn F (Icc 0 (stopTime δ σ T B f Z)) volume)
    (hb : ∀ u ∈ Icc 0 (stopTime δ σ T B f Z), |F u| ≤ M)
    (hgood : ∀ u ∈ Icc 0 (stopTime δ σ T B f Z), u ∉ A →
      |F u| ≤ C*(likelihoodScale δ N+max 0 (likelihood δ σ f u Z))) :
    ∀ t ∈ Icc 0 (stopTime δ σ T B f Z),
      |∫ u in Icc 0 t,F u| ≤ M*Real.exp (-likelihoodScale δ N) +
        C*(∫ u in Icc 0 t, likelihoodScale δ N+max 0 (likelihood δ σ f u Z)) := by
  let p := likelihoodScale δ N
  let S := stopTime δ σ T B f Z
  let H : ℝ → ℝ := fun u => C*(p+max 0 (likelihood δ σ f u Z))
  have hp : 0 ≤ p := Real.rpow_nonneg (by positivity) _
  have hstop := (stopTime_facts δ σ T pad Cdata cdata B hδ hδ' hσ hσ' hB hf N hN).2.1 Z
  intro t ht
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have hL : ContinuousOn (fun u => likelihood δ σ f u Z) (Icc 0 t) :=
    ((stop_likelihood_regular hf hN hσ hσ' (δ:=δ)).2.1 Z).mono
      (Icc_subset_Icc_right (ht.2.trans hstop.2))
  have hmax : ContinuousOn (fun u => max 0 (likelihood δ σ f u Z)) (Icc 0 t) := (show Continuous (fun x : ℝ => max 0 x) from continuous_const.max continuous_id).comp_continuousOn hL
  have hH : ContinuousOn H (Icc 0 t) := continuousOn_const.mul (continuousOn_const.add hmax)
  have hHI : IntegrableOn H (Icc 0 t) volume := hH.integrableOn_compact isCompact_Icc
  let A' := A ∩ Icc 0 t
  have hI := hFI.mono_set hsub
  have hbound := outer_integral_exception ht.1 hM (Real.exp_pos (-p)).le F H hI hHI A'
    (hA.inter measurableSet_Icc) inter_subset_right ((measure_mono inter_subset_left).trans hvol)
    (fun u _ => mul_nonneg hC (add_nonneg hp (le_max_left _ _)))
    (fun u hu huA => hgood u (hsub hu) (fun hh => huA ⟨hh,hu⟩)) (fun u hu => hb u (hsub hu.2))
  unfold H at hbound
  rw [integral_const_mul] at hbound
  exact hbound.trans_eq (add_comm _ _)

/-- Integrate the outermost slice estimate, paying the polynomial cap only
on an exponentially small exceptional length. -/
theorem outer_outer_path_integral {δ σ T pad Cdata cdata B C : ℝ}
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cdata cdata f)
    {N : ℕ} (hN : 2 ≤ N) (hδ : 0 < δ) (hσ : 0 < σ) (hσ' : σ < 1)
    {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    (hB : 0 < B) (hδ' : δ ≤ 1/100) (hC : 0 ≤ C)
    (hexp : (N:ℝ)^6*Real.exp (-likelihoodScale δ N) ≤ (N:ℝ)⁻¹)
    (Z : Config N) (A : Set ℝ) (hA : MeasurableSet A)
    (hvol : volume A ≤ ENNReal.ofReal (Real.exp (-likelihoodScale δ N)))
    (hgood : ∀ t ∈ Icc 0 (stopTime δ σ T B f Z), t ∉ A →
      |scoreSum f (outerForce χ δ σ N) t (particleFlow δ σ t Z)| ≤
        C*(likelihoodScale δ N+max 0 (likelihood δ σ f t Z))) :
    ∀ t ∈ Icc 0 (stopTime δ σ T B f Z),
      IntegrableOn (fun u => scoreSum f (outerForce χ δ σ N) u (particleFlow δ σ u Z)) (Icc 0 t) volume ∧
      |∫ u in Icc 0 t, scoreSum f (outerForce χ δ σ N) u (particleFlow δ σ u Z)| ≤
        16*Cdata*(N:ℝ)⁻¹ + C*(∫ u in Icc 0 t,
          likelihoodScale δ N+max 0 (likelihood δ σ f u Z)) := by
  have hn1 : 1 ≤ N := by omega
  have hnR : (1:ℝ) ≤ N := by exact_mod_cast hn1
  have hCd := hf.C_pos
  let K := outerForce χ δ σ N
  let F : ℝ → ℝ := fun u => scoreSum f K u (particleFlow δ σ u Z)
  let S := stopTime δ σ T B f Z
  let M := 16*Cdata*(N:ℝ)^6
  have hK := outer_exterior_kernels hχ hn1 hδ hσ hσ' K (by simp [K])
  have hstop := (stopTime_facts δ σ T pad Cdata cdata B hδ hδ' hσ hσ' hB hf N hn1).2.1 Z
  obtain ⟨hI,hcap⟩ := outer_actual_score_cap (δ:=δ) hf hn1 hσ hσ' K hK.1 hK.2.1
    (by positivity : 0 ≤ 2*(N:ℝ)^2) hK.2.2 Z S hstop
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcap' (u : ℝ) (hu : u ∈ Icc 0 S) : |F u| ≤ M := by
    refine (hcap u hu).trans ?_
    calc _ = 16*Cdata*(N:ℝ)^4 := by ring
      _ ≤ M := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hnR (by norm_num)) (by positivity)
  have hbound := outer_envelope_integral hf hn1 hσ hσ' hB hδ hδ' hC Z A hA hvol F hM hI hcap' hgood
  intro t ht
  refine ⟨hI.mono_set (Icc_subset_Icc_right ht.2),(hbound t ht).trans ?_⟩
  apply add_le_add _ le_rfl
  dsimp [M]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

end RepulsiveChaos
