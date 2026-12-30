module

public import RieszChaos.ProofsB.Cut.TreeIncident
public import RieszChaos.ProofsB.Cut.TreeIncidentLabels
public import RieszChaos.ProofsB.Cut.TreeIncidentTail
public import RieszChaos.ProofsB.Cut.RepTailLaw
public import RieszChaos.ProofsB.Cut.RepVelocity
public import RieszChaos.ProofsB.Cut.RepOrdinaryTrial

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal

/-- The full incident-pair bound for an ordinary strong-score trial. The
velocity truncation is at an arbitrary positive power and its complement
has arbitrarily small probability. -/
theorem cut_tree_incident_score (D : CutTrial) (hD : cut_is_score D) :
    cut_uniform D (fun N => (signH D.row N * signRstar D.row N ^ (1 + (D.row.d:ℝ)))^2)
    fun n N s B => ∀ w : ℝ → ℝ, Measurable w → (∀ t, |w t| ≤ 1) →
      ∀ i j k l : Fin N, i < j → k < l → (i,j) ≠ (k,l) → ¬cut_pair_disjoint (i,j) (k,l) →
      let p := cut_pair_term D n N s w
      |∫ Z, p i j Z * p k l Z ∂productLaw (D.F N) s N| ≤ B := by
  let hf := hD.1.toBaseProfile
  have H1 : cut_tree_E1_at D := cut_repeat_ordinary_trial D hD
  obtain ⟨Q,hQ,hgood⟩ := cut_tree_incident_restrict D hf hD.2.1 H1
  obtain ⟨K,hK,hcap⟩ := cut_tree_score_pair_envelope D hD
  obtain ⟨V,hV,hvel⟩ := cut_repeat_velocity_bound D.hα hf D.frame D.hχ D.hrow D.hd
  obtain ⟨L,hL,hLip⟩ := hf.score_boundedLipschitz.lipschitz
  let d : ℝ := D.row.d
  let e := (D.row.a : ℝ) * D.α
  let m := 2*((D.row.h : ℝ) + (D.row.Rstar : ℝ)*(1+d))
  let τ := 2*e+m
  have hd : 0 ≤ d := row_d_nonneg_of_isSignScaleRow D.hrow
  have hW : 0 ≤ (D.row.w : ℝ) := by
    have hr := D.hrow
    rcases hr with h | h <;> rw [h] <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  unfold cut_uniform
  filter_upwards [hgood,H1,eventually_ge_atTop (1:ℕ)] with n hgood hE hn
  intro η hη
  let C := Q * (2 * L * (2+V) * (4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)))^2
  obtain ⟨_,_,hE⟩ := hE 1 (by norm_num)
  refine ⟨C+2*K^2,by dsimp [C]; positivity,?_⟩
  filter_upwards [hgood,hvel,hE,cut_repeat_row_scales D.row D.hrow 0,
    prediction_good_probability_row_uniform D.hα D.hrow D.hd hf D.frame D.hχ τ,
    cut_repeat_mark_tail_eventually hf D.frame (show 0 < η/2 by positivity) τ,
    eventually_ge_atTop (1:ℕ)] with N hgood hvel hE hscale hg ht hN
  intro s hs w hw hw'
  let μ := productLaw (D.F N) s N
  let F := cut_chart_good D s N
  let X := {Z : Config N | ∀ i : Fin N, japaneseBracket (Z i) < (N:ℝ)^(η/2)}
  let G := F ∩ X
  let p := cut_pair_term D n N s w
  let S := (signH D.row N * signRstar D.row N ^ (1+d))^2
  let U := (2+V)*(N:ℝ)^(η/2)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N:ℝ) := zero_lt_one.trans_le hN1
  letI : IsProbabilityMeasure (oneParticleMeasure (D.F N s)) := D.prob N hN s (profileTimeInterval_subset hs)
  letI : IsFiniteMeasure μ := by unfold μ productLaw productMeasure; infer_instance
  have hF : MeasurableSet F := cut_repeat_good_meas D.hα hf.toC2 D.hχ D.hrow D.flow hs N
  have hX : MeasurableSet X := by
    have hj : Measurable (japaneseBracket : Phase → ℝ) := by unfold japaneseBracket phaseNormSq; fun_prop
    have heq : X = ⋂ i : Fin N, {Z : Config N | japaneseBracket (Z i) < (N:ℝ)^(η/2)} := by
      ext Z
      simp [X]
    rw [heq]
    exact MeasurableSet.iInter fun i => measurableSet_lt (hj.comp (measurable_pi_apply i)) measurable_const
  have hG : MeasurableSet G := hF.inter hX
  have hR : 2 * signRstar D.row N ≤ 1 := by
    have hW1 : signW D.row N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (neg_nonpos.mpr hW)
    linarith [hscale.2.2.2]
  have hNr : 1 ≤ (N:ℝ)^(η/2) := Real.one_le_rpow hN1 (by positivity)
  have hU : 2 * signRstar D.row N ≤ U := hR.trans (by dsimp [U]; nlinarith)
  have hvel' (a b : Fin N) (t : ℝ) (ht' : t ∈ Icc 0 (signH D.row N)) :
      ∀ᵐ Z ∂μ.restrict G, ‖velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N a b a t Z) -
        velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N a b b t Z)‖ ≤ U := by
    filter_upwards [ae_restrict_mem hG] with Z hZ
    by_cases hab : a=b
    · subst b; simp only [sub_self,norm_zero]; exact (mul_nonneg (by norm_num) (signRstar_pos D.row hN).le).trans hU
    have hv := hvel s hs n hn a b Z hab hZ.1 t ht'
    have hbr (z : Phase) : ‖velocity z‖ ≤ japaneseBracket z := by
      rw [← sq_le_sq₀ (norm_nonneg _) (japaneseBracket_pos z).le, japaneseBracket_sq]
      change ‖z.2‖ ^ 2 ≤ 1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      nlinarith [sq_nonneg ‖z.1‖]
    have ha := (hbr (Z a)).trans (hZ.2 a).le
    have hb := (hbr (Z b)).trans (hZ.2 b).le
    dsimp [U]
    nlinarith [mul_le_mul_of_nonneg_left hNr hV]
  have hsym (t : ℝ) (_ht' : t ∈ Icc 0 (signH D.row N)) (z z' : Phase) :
      ‖D.a N (flowClamp D.T (s + t)) z - D.a N (flowClamp D.T (s + t)) z'‖ ≤ L * phaseDist z z' := by
    rw [hD.2.2]
    exact hLip _ (flowClamp_mem D.hT _) z z'
  have hbad : μ.real Gᶜ ≤ 2*(N:ℝ)^(-τ) := by
    have hF' : μ.real Fᶜ ≤ (N:ℝ)^(-τ) := by
      have heq : Fᶜ = {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} := by
        ext Z
        simp [F,cut_chart_good]
      rw [heq]
      simpa [μ,hD.2.1] using hg s hs
    have hX' : μ.real Xᶜ ≤ (N:ℝ)^(-τ) := by
      have heq : Xᶜ = {Z : Config N | ∃ i : Fin N, (N:ℝ)^(η/2) ≤ japaneseBracket (Z i)} := by
        ext Z
        simp [X,not_forall,not_lt]
      rw [heq]
      simpa [μ,hD.2.1] using ht s hs
    change μ.real ((F ∩ X)ᶜ) ≤ _
    rw [compl_inter]
    exact ((measureReal_union_le _ _).trans (add_le_add hF' hX')).trans_eq (by ring)
  have htail (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l) :
      |∫ Z in Gᶜ, p i j Z * p k l Z ∂μ| ≤ 2*K^2*S := by
    refine (cut_tree_pair_bad (by positivity) (by positivity)
      (hcap n N hN s hs w hw' i j hij) (hcap n N hN s hs w hw' k l hkl)).trans ?_
    have heq : (N:ℝ)^(-τ) * ((K*(N:ℝ)^e) * (K*(N:ℝ)^e)) = K^2*S := by
      have hS : S = (N:ℝ)^(-m) := by
        dsimp [S,m,signH,signRstar,lengthScale]
        rw [← Real.rpow_mul hNp.le, ← Real.rpow_add hNp, ← Real.rpow_mul_natCast hNp.le]
        congr 1
        ring
      rw [hS, show (K*(N:ℝ)^e) * (K*(N:ℝ)^e) = K^2 * (N:ℝ)^(e+e) by
        rw [Real.rpow_add hNp]; ring, mul_left_comm, ← Real.rpow_add hNp]
      congr 2
      dsimp [τ]
      ring
    calc
      _ ≤ (2*(N:ℝ)^(-τ)) * ((K*(N:ℝ)^e) * (K*(N:ℝ)^e)) :=
        mul_le_mul_of_nonneg_right hbad (by positivity)
      _ = _ := by rw [mul_assoc,heq]; ring
  have hstar (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      |∫ Z in G, p i j Z * p i k Z ∂μ| ≤ C * (N:ℝ)^η * S := by
    have H := (hgood s hs G hG inter_subset_left L U hL hU hR hvel' hsym w hw hw' i j k hij
      (mem_predictionIndexSet.mpr ⟨hik.symm,hjk.symm⟩)).2
    refine H.trans_eq ?_
    dsimp [C,U,S]
    rw [show (N:ℝ)^η = ((N:ℝ)^(η/2))^2 by
      rw [pow_two, ← Real.rpow_add hNp]; congr 1; ring]
    ring
  have hb (i j k l : Fin N) (hi : i<j) (hk : k<l) (hne : (i,j) ≠ (k,l))
      (hdis : ¬cut_pair_disjoint (i,j) (k,l)) :
      |∫ Z in G, p i j Z * p k l Z ∂μ| ≤ C * (N:ℝ)^η * S := by
    have hsymp (a b : Fin N) : p a b = p b a := by
      funext Z
      simp only [p,cut_pair_term,cut_triple_raw_symm D n N s a b]
    exact cut_tree_incident_labels (fun a b c d => |∫ Z in G, p a b Z * p c d Z ∂μ| ≤ C*(N:ℝ)^η*S)
      (fun a b c d h => by simpa only [← hsymp a b] using h)
      (fun a b c d h => by simpa only [← hsymp c d] using h) hstar hi hk hne hdis
  intro i j k l hij hkl hneq hdis
  have hP := (cut_pair_repeat D n N s hN hs w hw hw' i j hij (hE s hs i j hij.ne)).1
  have hQ' := (cut_pair_repeat D n N s hN hs w hw hw' k l hkl (hE s hs k l hkl.ne)).1
  have hint : Integrable (fun Z => p i j Z * p k l Z) μ := hP.integrable_mul hQ'
  calc
    _ ≤ |∫ Z in G, p i j Z * p k l Z ∂μ| + |∫ Z in Gᶜ, p i j Z * p k l Z ∂μ| := by
      rw [← integral_add_compl hG hint]; exact abs_add_le _ _
    _ ≤ C * (N:ℝ)^η * S + 2*K^2*S := add_le_add (hb i j k l hij hkl hneq hdis) (htail i j k l hij.ne hkl.ne)
    _ ≤ _ := by
      have hNη : 1 ≤ (N:ℝ)^η := Real.one_le_rpow hN1 hη.le
      have hS : 0 ≤ S := by dsimp [S]; positivity
      have H := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNη (by positivity : 0 ≤ 2*K^2)) hS
      have H' : 2*K^2*S ≤ 2*K^2*(N:ℝ)^η*S := by simpa only [mul_one] using H
      exact (add_le_add (le_refl _) H').trans_eq (by change _ = (C + 2*K^2)*(N:ℝ)^η*S; ring)

end RieszChaos.ProofsB
