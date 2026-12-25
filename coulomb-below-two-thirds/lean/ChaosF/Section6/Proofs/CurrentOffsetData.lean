module
public import ChaosF.Section6.Proofs.OffsetDensity
public import ChaosF.Section6.Proofs.FrozenMeanCompactJets
public import ChaosF.Section6.Proofs.FrozenMeanSwitch
public import ChaosF.Section6.Proofs.CurrentSignedClip
public import ChaosF.Section6.Proofs.PairCapScales

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory ChaosF.S6 ChaosF.S7
open scoped ENNReal NNReal
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- The bump jets and speed-switch Lipschitz constant are chosen once
from the profile, not from N or any frozen receiver mark. -/
theorem current_profile_data (P : Prof) (hP : P.Ok) :
    ∃ J : ℝ,2≤J ∧ ∃ K : ℝ≥0,LipschitzWith K P.ω ∧
      Integrable P.ψ ∧ ∀ x∈ball (0:Pos) 3,∀ j≤8,‖iteratedFDeriv ℝ j P.ψ x‖≤J := by
  obtain ⟨J,hJ,hjet⟩ := frozen_uniform_jet_on_compact P.ψ (closedBall (0:Pos) 3)
    (isCompact_closedBall _ _) (∞ₛ) 8 (by simp) (fun x _=>hP.ψ.smooth.contDiffAt)
  obtain ⟨K,hK⟩ := frozen_speed_switch_lip P hP
  refine ⟨2+J,by linarith,K,hK,?_,?_⟩
  · apply hP.ψ.smooth.continuous.integrable_of_hasCompactSupport
    refine HasCompactSupport.intro (isCompact_closedBall (0:Pos) 1) ?_
    intro x hx
    exact hP.ψ.support x (by simpa [Metric.mem_closedBall,dist_zero_right] using hx)
  · intro x hx j hj
    exact (hjet x (ball_subset_closedBall hx) j hj).trans (by linarith)

/-- Both endpoint laws are probability laws on the unit ball and
have the actual density 1+O(R) times the same smooth bump. -/
theorem current_offset_data (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (J : ℝ) (hJ : 2≤J) (hψJ : ∀ x∈ball (0:Pos) 3,∀ j≤8,‖iteratedFDeriv ℝ j P.ψ x‖≤J) :
    ∃ D : ℝ,0<D ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (s : ℝ),
      N₀≤N→F.Setup s P Bs T pad Cf cf N→D*scRf N≤1/2 ∧
      IsProbabilityMeasure (F.hatLaw N s) ∧
      ∀ z : Phase,let p := F.offDens N s z
      IsProbabilityMeasure (F.offLaw N s z) ∧ (∀ᵐ y ∂F.offLaw N s z,‖y‖≤1) ∧
      Measurable p ∧ (∀ x,0≤p x ∧ p x≤2*J) ∧ (∀ x,1<‖x‖→p x=0) ∧
      ∀ x,|p x-P.ψ x|≤D*scRf N*P.ψ x := by
  obtain ⟨D,hD,N₀,hdata⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨N₁,hN₁⟩ := cap_small_power (501919*eta) (1/(2*D)) (by norm_num [eta]) (by positivity)
  refine ⟨D,hD,N₀+N₁,?_⟩
  intro F N s hN hF
  obtain ⟨hhat,hprob,hsupp,hdens⟩ := hdata F N s (by omega) hF
  have hR : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  have hr : D*scRf N≤1/2 := by
    have H := hN₁ N (by omega)
    have he : scRf N=(N:ℝ)^(-(501919*eta)) := by unfold scRf powScale; norm_num
    rw [←he] at H
    exact (mul_le_mul_of_nonneg_left H hD.le).trans_eq (by field_simp)
  refine ⟨hr,hhat,?_⟩
  intro z p
  have hPF : F.P.Ok := by rw [hF.prof]; exact hP
  have hswin : s∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.env.data.pad_pos,hF.ok.start,hF.mem.1],by linarith [hF.env.data.pad_pos,hF.ok.stop,hF.mem.2]⟩
  have hpcont : Continuous p := by
    unfold p Pred.offDens
    exact (hPF.ψ.smooth.continuous.mul (od_shift_cont (od_slice_cont hF.env.data hswin) (scRf N) z)).div_const _
  have hp0 (x : Pos) : 0≤p x := by
    unfold p Pred.offDens
    exact div_nonneg (mul_nonneg (hPF.ψ.nonneg _) (hF.env.data.positive s hswin _).le) (hdens z).1.le
  have hpd (x : Pos) : |p x-P.ψ x|≤D*scRf N*P.ψ x := (hdens z).2.2.2 x
  have hpb (x : Pos) : P.ψ x≤J := by
    by_cases hx : ‖x‖≤1
    · have hx' : x∈ball (0:Pos) 3 := by rw [Metric.mem_ball,dist_zero_right]; linarith
      have H := hψJ x hx' 0 (by norm_num)
      simpa only [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hP.ψ.nonneg _)] using H
    · rw [hP.ψ.support _ (lt_of_not_ge hx)]
      linarith
  have hpb' (x : Pos) : p x≤2*J := by
    have h := (abs_le.mp (hpd x)).2
    nlinarith only [h,hpb x,hJ,mul_le_mul_of_nonneg_right hr (hP.ψ.nonneg x)]
  have hpSupp (x : Pos) (hx : 1<‖x‖) : p x=0 := by
    have H := hpd x
    rw [hP.ψ.support x hx,mul_zero,sub_zero,abs_nonpos_iff] at H
    exact H
  refine ⟨hprob z,?_,hpcont.measurable,fun x=>⟨hp0 x,hpb' x⟩,hpSupp,hpd⟩
  have H := (measure_eq_zero_iff_ae_notMem (μ:=F.offLaw N s z)).mp (hsupp z)
  exact H.mono (fun x hx=>le_of_not_gt hx)

/-- Clipping does not alter the pair moments under the exact supported
offset laws, while the clipped integrand has a bound on all inputs. -/
theorem current_clip_pair_ae {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (Zh : Config N) (i j : Fin N)
    (h₁ : ∀ᵐ x ∂F.offLaw N L.I.a (Zh i),‖x‖≤1)
    (h₂ : ∀ᵐ y ∂F.offLaw N L.I.a (Zh j),‖y‖≤1)
    [IsProbabilityMeasure (F.offLaw N L.I.a (Zh i))]
    [IsProbabilityMeasure (F.offLaw N L.I.a (Zh j))] :
    currentClippedPairValue F L χ Zh i j=ᵐ[(F.offLaw N L.I.a (Zh i)).prod (F.offLaw N L.I.a (Zh j))]
      currentPairValue F L χ Zh i j := by
  have ha : ∀ᵐ xy ∂((F.offLaw N L.I.a (Zh i)).prod (F.offLaw N L.I.a (Zh j))),
      ‖xy.1‖≤1 ∧ ‖xy.2‖≤1 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_fst.norm measurable_const).inter
      (measurableSet_le measurable_snd.norm measurable_const))).mpr
    filter_upwards [h₁] with x hx
    exact h₂.mono fun y hy=>⟨hx,hy⟩
  exact ha.mono fun xy hxy=>current_clipped_pair_value_eq F L χ Zh i j xy hxy.1 hxy.2

end ChaosF.Proofs
