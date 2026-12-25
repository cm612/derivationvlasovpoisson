module
public import RepulsiveChaos.Stress.Pressure.CubeMeasure
public import RepulsiveChaos.Stress.Chord.Weights

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Metric
open scoped ENNReal

theorem lattice_frame_dist_ge_one (a b : Frame) (hab : a ≠ b) :
    1 ≤ dist (frameVec a) (frameVec b) := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
  have h₁ : (1:ℤ) ≤ |a i-b i| := by
    have h0 : 0 < |a i-b i| := abs_pos.mpr (sub_ne_zero.mpr hi)
    omega
  have h₂ : (1:ℝ) ≤ |(a i:ℝ)-(b i:ℝ)| := by exact_mod_cast h₁
  rw [dist_eq_norm]
  refine h₂.trans ?_
  simpa [frameVec,Real.norm_eq_abs] using PiLp.norm_apply_le (frameVec a-frameVec b) i

theorem lattice_shell_card (S : Finset Frame) (T : ℝ) (hT : 0 ≤ T)
    (hS : ∀ b ∈ S, T ≤ ‖frameVec b‖ ∧ ‖frameVec b‖ < T+1) :
    (S.card:ℝ) ≤ 1000*(1+T)^2 := by
  let B (b : Frame) := Metric.ball (frameVec b) (1/3:ℝ)
  let A := Metric.ball (0:Pos) (T+2)
  let A' := Metric.ball (0:Pos) (max 0 (T-1))
  have hsub : A' ⊆ A := Metric.ball_subset_ball (max_le (by linarith) (by linarith))
  have hdisj : Set.PairwiseDisjoint (↑S : Set Frame) B := by
    intro b hb b' hb' hne
    change Disjoint (B b) (B b')
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 := lattice_frame_dist_ge_one b b' hne
    have ht := dist_triangle (frameVec b) x (frameVec b')
    change dist x (frameVec b) < 1/3 at hx
    change dist x (frameVec b') < 1/3 at hx'
    rw [dist_comm (frameVec b) x] at ht
    linarith
  have hU : (⋃ b ∈ S,B b) ⊆ A \ A' := by
    intro x hx
    obtain ⟨b,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hb,hx⟩ := Set.mem_iUnion.mp hx
    have hh : ‖x-frameVec b‖ < 1/3 := by simpa [B,Metric.mem_ball,dist_eq_norm] using hx
    have ht := hS b hb
    have hx1 : ‖x‖ < T+2 := by linarith [norm_sub_norm_le x (frameVec b)]
    have hx2 : max 0 (T-1) ≤ ‖x‖ := by
      refine max_le (norm_nonneg _) ?_
      linarith [norm_sub_norm_le (frameVec b) x, norm_sub_rev (frameVec b) x]
    exact ⟨by simpa [A,Metric.mem_ball,dist_zero_right] using hx1,by simpa [A',Metric.mem_ball,dist_zero_right] using not_lt.mpr hx2⟩
  have hm := measure_mono (μ:=volume) hU
  rw [measure_biUnion_finset hdisj (fun b _ => measurableSet_ball)] at hm
  have hA' : MeasurableSet A' := measurableSet_ball
  have hfinite : volume A' ≠ ⊤ := measure_ball_lt_top.ne
  rw [measure_sdiff hsub hA'.nullMeasurableSet hfinite] at hm
  have hg (b : Frame) : volume (B b) = ENNReal.ofReal ((1/3:ℝ)^3*pressureBallMass 3) :=
    pressure_volume_ball (by decide) _ (by norm_num)
  simp_rw [hg] at hm
  have hAT : volume A = ENNReal.ofReal ((T+2)^3*pressureBallMass 3) := pressure_volume_ball (by decide) _ (by positivity)
  have hAT' : volume A' = ENNReal.ofReal ((max 0 (T-1))^3*pressureBallMass 3) := pressure_volume_ball (by decide) _ (by positivity)
  rw [hAT,hAT'] at hm
  simp only [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity : 0 ≤ (S.card:ℝ))] at hm
  have hBm := pressureBallMass_pos 3
  rw [← ENNReal.ofReal_sub _ (by positivity : 0 ≤ (max 0 (T-1))^3*pressureBallMass 3)] at hm
  have hdiff : 0 ≤ (T+2)^3*pressureBallMass 3-(max 0 (T-1))^3*pressureBallMass 3 := by
    apply sub_nonneg.mpr
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _) (by exact max_le (by linarith) (by linarith)) _) hBm.le
  have hh := (ENNReal.ofReal_le_ofReal_iff hdiff).mp hm
  have hcard : (S.card:ℝ)*(1/3:ℝ)^3 ≤ (T+2)^3-(max 0 (T-1))^3 := by
    have h' : ((S.card:ℝ)*(1/3:ℝ)^3)*pressureBallMass 3 ≤ ((T+2)^3-(max 0 (T-1))^3)*pressureBallMass 3 := by
      convert hh using 1 <;> ring
    exact le_of_mul_le_mul_right h' hBm
  have hpoly : (T+2)^3-(max 0 (T-1))^3 ≤ 36*(1+T)^2 := by
    by_cases h : 1 ≤ T
    · rw [max_eq_right (by linarith : 0 ≤ T-1)]
      nlinarith
    · rw [max_eq_left (by linarith : T-1 ≤ 0),zero_pow (by norm_num),sub_zero]
      have hh : (T+2)^3 ≤ 27 := by
        exact (pow_le_pow_left₀ (by positivity) (show T+2 ≤ 3 by linarith) 3).trans (by norm_num)
      nlinarith
  norm_num at hcard
  nlinarith [hcard,hpoly]

/-- M5.4: exact exponential frame tail with quadratic prefactor (3D shell counting). -/
theorem frame_tail_sum :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (F : Finset Frame) (R : ℝ), 0 ≤ R →
      ∑ b ∈ F.filter (fun b => R < ‖frameVec b‖), Real.exp (-‖frameVec b‖) ≤
        C₃ * (1 + R) ^ 2 * Real.exp (-R) := by
  classical
  obtain ⟨K,hK,hKbd⟩ := StressChord.poly_exp_bound 2
  have hsum : Summable (fun m : ℕ => (1+(m:ℝ))^2*Real.exp (-(m:ℝ))) := by
    have hgeo : Summable (fun m : ℕ => K*(Real.exp (-1/2:ℝ))^m) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hgeo
    intro m
    rw [← Real.exp_natCast_mul]
    convert hKbd (m:ℝ) (by positivity) using 1
    congr 1
    ring
  let C := ∑' m : ℕ, (1+(m:ℝ))^2*Real.exp (-(m:ℝ))
  have hC : 0 ≤ C := tsum_nonneg (fun _ => by positivity)
  refine ⟨1000*(C+1),by positivity,?_⟩
  intro F R hR
  let S := F.filter (fun b => R<‖frameVec b‖)
  let shell (b : Frame) : ℕ := ⌊‖frameVec b‖-R⌋₊
  let E := S.image shell
  have hshell (b : Frame) (hb : b ∈ S) : R+(shell b:ℝ) ≤ ‖frameVec b‖ ∧ ‖frameVec b‖ < R+(shell b:ℝ)+1 := by
    have hh := (Finset.mem_filter.mp hb).2
    have hf := Nat.floor_le (sub_nonneg.mpr hh.le)
    have hf' := Nat.lt_floor_add_one (‖frameVec b‖-R)
    constructor <;> dsimp [shell] <;> linarith
  have hbin (m : ℕ) :
      ∑ b ∈ S.filter (fun b => shell b=m), Real.exp (-‖frameVec b‖) ≤
        1000*(1+R)^2*Real.exp (-R)*((1+(m:ℝ))^2*Real.exp (-(m:ℝ))) := by
    let S' := S.filter (fun b => shell b=m)
    have hS' (b : Frame) (hb : b ∈ S') : R+(m:ℝ) ≤ ‖frameVec b‖ ∧ ‖frameVec b‖<R+(m:ℝ)+1 := by
      obtain ⟨hb,he⟩ := Finset.mem_filter.mp hb
      simpa [he] using hshell b hb
    have hcnt := lattice_shell_card S' (R+(m:ℝ)) (by positivity) hS'
    calc
      _ ≤ ∑ b ∈ S',Real.exp (-(R+(m:ℝ))) := Finset.sum_le_sum fun b hb => Real.exp_le_exp.mpr (neg_le_neg (hS' b hb).1)
      _ = (S'.card:ℝ)*Real.exp (-(R+(m:ℝ))) := by simp [nsmul_eq_mul]
      _ ≤ 1000*(1+(R+(m:ℝ)))^2*Real.exp (-(R+(m:ℝ))) := mul_le_mul_of_nonneg_right hcnt (Real.exp_nonneg _)
      _ ≤ _ := by
        have hpoly : 1+(R+(m:ℝ)) ≤ (1+R)*(1+(m:ℝ)) := by nlinarith [mul_nonneg hR (show 0 ≤ (m:ℝ) by positivity)]
        have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(R+(m:ℝ))) hpoly 2
        rw [neg_add,Real.exp_add]
        calc
          _ ≤ 1000*((1+R)*(1+(m:ℝ)))^2*(Real.exp (-R)*Real.exp (-(m:ℝ))) := by gcongr
          _ = _ := by ring
  change (∑ b ∈ S,Real.exp (-‖frameVec b‖)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (t:=E) (fun b hb => Finset.mem_image.mpr ⟨b,hb,rfl⟩) (f:=fun b => Real.exp (-‖frameVec b‖))]
  calc
    _ ≤ ∑ m ∈ E,1000*(1+R)^2*Real.exp (-R)*((1+(m:ℝ))^2*Real.exp (-(m:ℝ))) := Finset.sum_le_sum fun m _ => hbin m
    _ = 1000*(1+R)^2*Real.exp (-R)*∑ m ∈ E,((1+(m:ℝ))^2*Real.exp (-(m:ℝ))) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      have hh := hsum.sum_le_tsum E (fun _ _ => by positivity)
      have h := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1000*(1+R)^2*Real.exp (-R))
      calc
        _ ≤ 1000*(1+R)^2*Real.exp (-R)*C := h
        _ ≤ _ := by
          rw [show 1000*(C+1)*(1+R)^2*Real.exp (-R)=1000*(1+R)^2*Real.exp (-R)*(C+1) by ring]
          gcongr; linarith

end RepulsiveChaos
