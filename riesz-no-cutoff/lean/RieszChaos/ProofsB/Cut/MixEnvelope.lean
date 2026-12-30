module

public import RieszChaos.ProofsB.Cut.ForestEnvelope
public import RieszChaos.ProofsB.Cut.PathTrial
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

noncomputable def cut_mix_rate (N : ℕ) : ℝ := min (1/2 : ℝ) ((N:ℝ)^(-2:ℝ))

theorem cut_mix_rate_pos {N : ℕ} (hN : 1 ≤ N) : 0 < cut_mix_rate N :=
  lt_min (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _)

theorem cut_mix_rate_mem {N : ℕ} (hN : 1 ≤ N) : cut_mix_rate N ∈ Ioc (0:ℝ) (1/2) :=
  ⟨cut_mix_rate_pos hN,min_le_left _ _⟩

theorem cut_mix_forward_growth (D : CutTrial) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval D.T, ∀ w : Phase,
      ‖D.flow.Φ t 0 w‖ ≤ C*(1+‖w‖) := by
  obtain ⟨M,hM0,hM⟩ := (cut_path_trial D).field_boundedLipschitz.bounded
  refine ⟨(1 + M) * Real.exp (D.T + 1), by positivity, fun t ht w => ?_⟩
  obtain ⟨ht0, ht1⟩ := ht
  have hcont : ContinuousOn (fun r => D.flow.Φ r 0 w) (Icc 0 t) := fun r _ =>
    (D.clamped.deriv 0 w r).continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Ico 0 t, HasDerivWithinAt (fun r => D.flow.Φ r 0 w)
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g) x (D.flow.Φ x 0 w)) (Ici x) x :=
    fun x _ => (D.clamped.deriv 0 w x).hasDerivWithinAt
  have hstart : ‖(fun r => D.flow.Φ r 0 w) 0‖ ≤ ‖w‖ := by
    show ‖D.flow.Φ 0 0 w‖ ≤ ‖w‖
    rw [D.clamped.self 0 w]
  have hbound : ∀ x ∈ Ico 0 t,
      ‖CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g) x (D.flow.Φ x 0 w)‖ ≤
        1 * ‖(fun r => D.flow.Φ r 0 w) x‖ + M := by
    intro x hx
    have hxI : x ∈ profileTimeInterval D.T := ⟨hx.1, by linarith [hx.2, ht1]⟩
    let y := D.flow.Φ x 0 w
    change ‖CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g) x y‖ ≤
      1*‖y‖+M
    rw [one_mul]
    have he : CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g) x y =
      (velocity y,rieszField D.α D.g x (position y)) := by
      simp [CoulombCutoff.vlasovField,flowClampedRieszField,flowClamp_eq_of_mem hxI,
        velocity,position]
    rw [he,Prod.norm_def]
    exact max_le ((norm_snd_le y).trans (le_add_of_nonneg_right hM0))
      ((hM x hxI y).trans (le_add_of_nonneg_left (norm_nonneg _)))
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun r => D.flow.Φ r 0 w)
    (f' := fun x => CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g) x (D.flow.Φ x 0 w))
    (δ := ‖w‖) (K := 1) (ε := M) (a := 0) (b := t) hcont hder hstart hbound t ⟨ht0, le_rfl⟩
  have hg : gronwallBound ‖w‖ 1 M (t - 0) = ‖w‖ * Real.exp t + M * (Real.exp t - 1) := by
    simp [gronwallBound]
  rw [hg] at key
  have he : Real.exp t ≤ Real.exp (D.T + 1) := Real.exp_le_exp.mpr ht1
  have he0 : 0 ≤ Real.exp t := (Real.exp_pos t).le
  have ha1 : (‖w‖ + M) * Real.exp t ≤ ((1 + ‖w‖) * (1 + M)) * Real.exp (D.T + 1) := by
    have hh : ‖w‖ + M ≤ (1 + ‖w‖) * (1 + M) := by nlinarith [norm_nonneg w]
    exact mul_le_mul hh he he0 (by positivity)
  have hfin : ‖w‖ * Real.exp t + M * (Real.exp t - 1) ≤ (1 + M) * Real.exp (D.T + 1) * (1 + ‖w‖) := by
    nlinarith [mul_nonneg hM0 he0]
  exact key.trans hfin

theorem cut_mix_density_decay (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N t, t ∈ profileTimeInterval D.T → ∀ z,
      0 ≤ D.F N t z ∧ D.F N t z * (1 + ‖z‖)^k ≤ C := by
  obtain ⟨G₀,hGpos,_,_,_,hGdec,_,_,hF⟩ := hm.mixture
  obtain ⟨C,hC,hg⟩ := hm.schwartz.bound 0 k
  obtain ⟨B,hG₀⟩ := hGdec 0 k
  have hB₀ : 0 ≤ B := by have hh := hG₀ 0; exact (by positivity : 0 ≤
    (1 + ‖(0:Phase)‖)^k * ‖iteratedFDeriv ℝ 0 G₀ 0‖).trans hh
  obtain ⟨L,hL,hFlow⟩ := cut_mix_forward_growth D
  refine ⟨(2:ℝ)^k*C + (1+L)^k*B,by positivity,?_⟩
  intro N t ht z
  let φ := D.flow.Φ
  let y := φ 0 t z
  let η := cut_mix_rate N
  have hη : 0 ≤ η := le_min (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hη₁ : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h0 : 0 ∈ profileTimeInterval D.T := ⟨le_rfl,by linarith [D.hT]⟩
  have hBack : φ t 0 y = z := by
    have hchar := D.frame.characteristics
    exact (hchar.composition t ht 0 h0 t ht z).trans (hchar.identity t ht z)
  have hNorm (q : Phase) : ‖q‖ ≤ japaneseBracket q := by
    rw [Prod.norm_def]
    apply max_le
    · rw [← sq_le_sq₀ (norm_nonneg _) (japaneseBracket_pos q).le,japaneseBracket_sq]
      change ‖q.1‖^2 ≤ 1 + (‖q.1‖^2 + ‖q.2‖^2)
      nlinarith [sq_nonneg ‖q.2‖]
    · rw [← sq_le_sq₀ (norm_nonneg _) (japaneseBracket_pos q).le,japaneseBracket_sq]
      change ‖q.2‖^2 ≤ 1 + (‖q.1‖^2 + ‖q.2‖^2)
      nlinarith [sq_nonneg ‖q.1‖]
  have hgb : D.g t z * (1+‖z‖)^k ≤ (2:ℝ)^k*C := by
    have hh := hg t ht z
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hm.nonnegative t ht z)] at hh
    have hn : 1+‖z‖ ≤ 2*japaneseBracket z := by
      linarith [hNorm z,RieszChaos.Proofs.pr_jb_one_le z]
    calc
      _ ≤ D.g t z * (2*japaneseBracket z)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) (hm.nonnegative t ht z)
      _ = (2:ℝ)^k * (japaneseBracket z^k * D.g t z) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  have hGb : G₀ y * (1+‖z‖)^k ≤ (1+L)^k*B := by
    have hh := hG₀ y
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hGpos y).le] at hh
    have hz := hFlow t ht y
    change ‖φ t 0 y‖ ≤ L * (1 + ‖y‖) at hz
    rw [hBack] at hz
    have hn : 1+‖z‖ ≤ (1+L)*(1+‖y‖) := by linarith [norm_nonneg y]
    calc
      _ ≤ G₀ y * ((1+L)*(1+‖y‖))^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) (hGpos y).le
      _ = (1+L)^k * ((1+‖y‖)^k * G₀ y) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  rw [hF N t z ht]
  change 0 ≤ (1-η)*D.g t z+η*G₀ y ∧
    (((1-η)*D.g t z+η*G₀ y)*(1+‖z‖)^k) ≤ _
  have hnn₁ := mul_nonneg (hm.nonnegative t ht z) (show 0 ≤ (1+‖z‖)^k by positivity)
  have hnn₂ := mul_nonneg (hGpos y).le (show 0 ≤ (1+‖z‖)^k by positivity)
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hη₁) (hm.nonnegative t ht z))
    (mul_nonneg hη (hGpos y).le),?_⟩
  calc
    _ = (1-η)*(D.g t z*(1+‖z‖)^k)+η*(G₀ y*(1+‖z‖)^k) := by ring
    _ ≤ D.g t z*(1+‖z‖)^k+G₀ y*(1+‖z‖)^k :=
      add_le_add (mul_le_of_le_one_left hnn₁ (sub_le_self _ hη))
        (mul_le_of_le_one_left hnn₂ hη₁)
    _ ≤ _ := add_le_add hgb hGb

theorem cut_mix_chart_weight (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Icc 0 D.T → ∀ z,
      ENNReal.ofReal (D.F N s z) ≤ cut_chart_weight C (velocity z) := by
  obtain ⟨C,hC,h⟩ := cut_mix_density_decay D hm 8
  refine ⟨C,hC,fun N s hs z => ENNReal.ofReal_le_ofReal ?_⟩
  have ⟨hF₀,hF⟩ := h N s (show s ∈ profileTimeInterval D.T from ⟨hs.1,by linarith [hs.2]⟩) z
  have hn : ‖velocity z‖ ≤ ‖z‖ := norm_snd_le z
  have h₀ : 0 ≤ ‖velocity z‖ := norm_nonneg _
  have hpol : (1+‖velocity z‖^2)^4 ≤ (1+‖z‖)^8 := by
    rw [show (8:ℕ) = 2*4 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [pow_le_pow_left₀ h₀ hn 2, norm_nonneg z]) _
  have hm₀ : 0 < 1+‖velocity z‖^2 := by positivity
  change D.F N s z ≤ C * (1+‖velocity z‖^2)^(-4:ℝ)
  rw [show (-4:ℝ) = -((4:ℕ):ℝ) by norm_num, Real.rpow_neg hm₀.le, Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hm₀ _)).2 ((mul_le_mul_of_nonneg_left hpol hF₀).trans hF)

theorem cut_mix_forest_envelope (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ (C : ℝ) (ν : Measure Pos), 0 ≤ C ∧ IsFiniteMeasure ν ∧
      ν ≤ ENNReal.ofReal C • (volume : Measure Pos) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T, vlasovMeasure (D.F N) s ≤ volume.prod ν := by
  obtain ⟨C,hC,hW⟩ := cut_mix_chart_weight D hm
  let ν := (volume : Measure Pos).withDensity (cut_chart_weight C)
  let _ : IsFiniteMeasure ν := cut_chart_weight_finite C
  refine ⟨C,ν,hC,inferInstance,?_,?_⟩
  · rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ (cut_chart_weight_bound hC))
  · intro N hn s hs
    exact cut_forest_envelope (D.meas N hn s (show s ∈ profileTimeInterval D.T from ⟨hs.1,by linarith [hs.2]⟩))
      (cut_chart_weight_meas C) (hW N s hs)

end RieszChaos.ProofsB
