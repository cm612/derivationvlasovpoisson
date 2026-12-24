module
public import ChaosF.Section5.Proofs.MidTelescoping
public import ChaosF.Section5.Proofs.PieceCentring
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos
open scoped NNReal

lemma mid_radialForce_cont (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (K : Pos → Pos) (hK : Continuous K) (r : ℝ) : Continuous (radialForce χ K r) :=
  (hχ.smooth.continuous.comp (continuous_norm.div_const r)).smul hK

lemma mid_radialForce_odd (χ : ℝ → ℝ) (K : Pos → Pos) (hKodd : ∀ x,K (-x)= -K x)
    (r : ℝ) (x : Pos) : radialForce χ K r (-x)= -radialForce χ K r x := by
  unfold radialForce
  rw [norm_neg,hKodd,smul_neg]

/-- The central ball remainder is controlled by oddness at the origin
and the first derivative of the smooth force, not its large sup cap. -/
theorem mid_tiny_force_bound (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (K : Pos → Pos) (hK : ContDiff ℝ 1 K) (hK0 : K 0=0)
    (ρ r B : ℝ) (hρ : 0<ρ) (hr : 0<r) (hB : 0≤B)
    (hb : ∀ x,‖fderiv ℝ K x‖≤ B*(ρ+‖x‖)^(-3:ℝ)) (x : Pos) :
    ‖radialForce χ K r x‖≤2*B*r*(ρ^3)⁻¹ := by
  let M := B*(ρ^3)⁻¹
  have hM : 0≤M := by positivity
  have hder (x : Pos) : ‖fderiv ℝ K x‖≤M := by
    have hrp : 0<ρ+‖x‖ := by positivity
    refine (hb x).trans ?_
    rw [Real.rpow_neg hrp.le,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hρ 3)
      (pow_le_pow_left₀ hρ.le (by linarith [norm_nonneg x]) 3)) hB
  let L : ℝ≥0 := ⟨M,hM⟩
  have hLip : LipschitzWith L K := lipschitzWith_of_nnNorm_fderiv_le (hK.differentiable (by norm_num))
    (fun x=>by exact_mod_cast hder x)
  have hlin : ‖K x‖≤M*‖x‖ := by
    have h := hLip.dist_le_mul x 0
    rw [hK0,dist_zero_right,dist_zero_right] at h
    exact h
  by_cases hx : ‖x‖≤2*r
  · unfold radialForce
    rw [norm_smul,Real.norm_of_nonneg (hχ.range _).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2).trans (hlin.trans ?_)
    exact (mul_le_mul_of_nonneg_left hx hM).trans_eq (by dsimp [M]; ring)
  · unfold radialForce
    rw [hχ.outer _ ((le_div_iff₀ hr).mpr (by linarith [lt_of_not_ge hx])),zero_smul,norm_zero]
    positivity

/-- Uniform N^-3 error of the discarded inner ball in the primitive.
The extra inverse N from the particle charge absorbs the fixed constant. -/
theorem mid_tiny_primitive (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (B T pad C c : ℝ) :
    ∃ N₀ : ℕ,∀ E : Env,E.Good pad C c → E.T=T → ∀ N : ℕ,N₀≤N → 2≤N →
      ∀ K : Pos → Pos, ContDiff ℝ 1 K → (∀ x,K (-x)= -K x) →
      (∀ x,‖fderiv ℝ K x‖≤B*(scRho N+‖x‖)^(-3:ℝ)) →
      ∀ r : ℝ,0<r → r≤(N:ℝ)^(-5:ℝ) → ∀ t∈Icc 0 T,∀ z z' : Phase,
        |primitiveP E.f E.φ (radialForce χ K r) N (scTau N) t z z'|≤(N:ℝ)^(-3:ℝ) := by
  by_cases hg : 0<pad ∧ 0<C
  · obtain ⟨hp,hC⟩ := hg
    let B₀ := max 0 B
    have hB₀ : 0≤B₀ := le_max_left _ _
    obtain ⟨N₁,hN₁⟩ := visit_tau_small (pad/2) (by positivity)
    let N₀ := max N₁ ⌈8*C*B₀⌉₊
    refine ⟨N₀,?_⟩
    intro E hE hT N hN h2 K hK hKodd hb r hr hrN t ht z z'
    let τ := scTau N
    let ρ := scRho N
    have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hNreal : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hρ : 0<ρ := Real.rpow_pos_of_pos hn _
    have hτ : 0<τ := Real.rpow_pos_of_pos hn _
    have hτ1 : τ≤1 := Real.rpow_le_one_of_one_le_of_nonpos hNreal (by norm_num [scTau,powScale,eta])
    have hτpad : τ≤pad/2 := hN₁ N (by omega)
    have hK0 : K 0=0 := by
      have h := hKodd 0
      rw [neg_zero] at h
      have hsum : (2:ℝ) • K 0 = 0 := by
        rw [two_smul]
        nth_rewrite 2 [h]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)
    let P := radialForce χ K r
    let M := 2*B₀*r*(ρ^3)⁻¹
    have hM : 0≤M := by positivity
    have hPb (x : Pos) : ‖P x‖≤M :=
      mid_tiny_force_bound χ hχ K hK hK0 ρ r B₀ hρ hr hB₀
        (fun x=>(hb x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) x
    have hPodd := mid_radialForce_odd χ K hKodd r
    let F := fun u=> (1-u/τ)*centredScore E.f P (t+u) (E.φ (t+u) t z) (E.φ (t+u) t z')
    have hFb (u : ℝ) (hu : u∈Icc 0 τ) : ‖F u‖≤4*C*M := by
      have hwin : t+u∈paddedWindow E.T pad := by
        rw [hT]
        exact ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
      have hw : 0≤1-u/τ := sub_nonneg.mpr ((div_le_iff₀ hτ).mpr (by simpa using hu.2))
      have hw' : 1-u/τ≤1 := by linarith [div_nonneg hu.1 hτ.le]
      unfold F
      rw [norm_mul,Real.norm_of_nonneg hw]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans
        (piece_centred_bounded hE.data.toRepulsive hwin P (mid_radialForce_cont χ hχ K hK.continuous r).measurable hPodd M hM hPb _ _)
    have hInt : ‖∫ u in Icc 0 τ,F u‖≤4*C*M*τ := by
      have h := norm_integral_le_of_norm_le (integrable_const (μ:=volume.restrict (Icc 0 τ)) (c:=4*C*M))
        ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hFb))
      rwa [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
        ENNReal.toReal_ofReal hτ.le,mul_comm τ] at h
    have hpow : (ρ^3)⁻¹≤(N:ℝ)^2 := by
      have heq : (ρ^3)⁻¹=(N:ℝ)^(1697253*eta) := by
        unfold ρ scRho powScale
        rw [← Real.rpow_natCast,← Real.rpow_mul hn.le,← Real.rpow_neg hn.le]
        congr 1
        norm_num [eta]
      rw [heq,← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num [eta])
    have hq : 0≤charge N := by unfold charge; positivity
    have hCbound : 8*C*B₀≤(N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right N₁ _) hN)
    unfold primitiveP
    rw [abs_mul,abs_of_nonneg (by unfold charge; positivity)]
    change charge N*‖∫ u in Icc 0 τ,F u‖≤_
    apply (mul_le_mul_of_nonneg_left hInt (by unfold charge; positivity)).trans
    calc
      _ = (8*C*B₀)*charge N*r*(ρ^3)⁻¹*τ := by unfold M; ring
      _ ≤ (N:ℝ)*charge N*((N:ℝ)^(-5:ℝ))*((N:ℝ)^2)*1 := by gcongr <;> positivity
      _ = _ := by
        unfold charge
        rw [Real.rpow_neg hn.le,Real.rpow_neg hn.le,show (5:ℝ)=((5:ℕ):ℝ) by norm_num,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_natCast]
        field_simp
  · exact ⟨0,fun E hE=>False.elim (hg ⟨hE.data.pad_pos,hE.data.C_pos⟩)⟩

end ChaosF.Proofs
