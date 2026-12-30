module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section2.Proofs.ImpEncSum
public import ChaosF.Section6.Proofs.PairCapKernel

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory
open scoped ENNReal

/-- The full core force, including its transition, has the same
dyadic inverse-square majorant as a truncated exterior force,
with only a factor two. -/
theorem coef_core_dyadic {ζ : ℝ→ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0<ε)
    {K : ℕ} (hK : 4/ε≤(2:ℝ)^K) (x : Pos) :
    ‖coreForce ζ ε x‖≤2*(1+∑ k∈range K,if ‖x‖≤(1/2:ℝ)^k then (4:ℝ)^(k+1) else 0) := by
  have hcap := cap_core_bound hζ hε x
  let y := max ε ‖x‖
  have hy : 0<y := hε.trans_le (le_max_left _ _)
  have hys : ‖x‖≤y := le_max_right _ _
  have hsum0 : 0≤∑ k∈range K,if ‖x‖≤(1/2:ℝ)^k then (4:ℝ)^(k+1) else 0 := sum_nonneg fun _ _=>by split_ifs <;> positivity
  by_cases hy1 : 1<y
  · have hsq : 1≤y^2 := by nlinarith
    have he : 2/y^2≤2 := by exact (div_le_iff₀ (by positivity)).2 (by linarith)
    exact hcap.trans (he.trans (by linarith))
  · have hx : (1:ℝ)≤1/y := (le_div_iff₀ hy).2 (by linarith)
    obtain ⟨n,hn1,hn2⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ)<2)
    have hnK : n<K := by
      have h4 : 1/y<4/ε := by
        apply (div_lt_div_iff₀ hy hε).mpr
        have he : ε≤y := le_max_left _ _
        linarith
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).1 (lt_of_le_of_lt hn1 (lt_of_lt_of_le h4 hK))
    have hyn : y≤(1/2:ℝ)^n := by
      have he := (le_div_iff₀ hy).1 hn1
      rw [div_pow,one_pow]
      exact (le_div_iff₀ (by positivity : 0<(2:ℝ)^n)).2 (by simpa [mul_comm] using he)
    have hterm : (4:ℝ)^(n+1)≤∑ k∈range K,if ‖x‖≤(1/2:ℝ)^k then (4:ℝ)^(k+1) else 0 := by
      have he := single_le_sum (f:=fun k=>if ‖x‖≤(1/2:ℝ)^k then (4:ℝ)^(k+1) else 0)
        (fun _ _=>by split_ifs <;> positivity) (mem_range.mpr hnK)
      rw [if_pos (hys.trans hyn)] at he
      exact he
    have hpow : (1/y)^2≤(4:ℝ)^(n+1) := by
      have h := (pow_lt_pow_left₀ hn2 (by positivity) (by norm_num : (2:ℕ)≠0)).le
      have he : ((2:ℝ)^(n+1))^2=(4:ℝ)^(n+1) := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
      rwa [he] at h
    have h : 2/y^2≤2*(4:ℝ)^(n+1) := by
      rw [div_pow,one_pow] at hpow
      rw [show 2/y^2=2*(1/y^2) by ring]
      exact mul_le_mul_of_nonneg_left hpow (by norm_num)
    exact hcap.trans (h.trans (by linarith))

/-- Conditional second moment of the nonnegative time-integrated
dyadic majorant. The issuing mark may be arbitrary. -/
theorem coef_dyadic_second {T pad Cf cf : ℝ} {f : ℝ→Phase→ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ→ℝ→Phase→Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0≤B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    {ε a c e : ℝ} (hε : 0<ε) (hε1 : ε≤1) (ha : a∈paddedWindow T pad)
    (hc : c∈paddedWindow T pad) (he : e∈paddedWindow T pad)
    (hce : c<e) (hl : e-c≤u₀) (hl1 : e-c≤1) (hεl : ε≤e-c) :
    ∃ K : ℕ,4/ε≤(2:ℝ)^K ∧ (2:ℝ)^K≤8/ε ∧ (K:ℝ)≤6*(1+|Real.log ε|) ∧
      ∀ z : Phase, (∫ z',((e-c)+(∫ u in Ioc c e,iq_Ac K φ a c e z z' u))^2 ∂(RepulsiveChaos.markLaw f a))≤
        (2*(1+18432*B))*(e-c)*(1+|Real.log ε|)^3 := by
  obtain ⟨K,hK1,hK2,hK3⟩ := ie_K_exists hε hε1
  refine ⟨K,hK1,hK2,hK3,?_⟩
  intro z
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) := (dns_markLaw_facts hf.toDensData a ha).1
  haveI : IsFiniteMeasure (volume.restrict (Ioc c e)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hAm : Measurable (fun p : ℝ×Phase=>iq_Ac K φ a c e z p.2 p.1) := iq_Ac_meas (K:=K) hφ ha hc he hce.le z
  have hAM : ∀ (u : ℝ) (z' : Phase),iq_Ac K φ a c e z z' u≤∑ k∈range K,(4:ℝ)^(k+1) := fun u z'=>iq_Ac_le K φ a c e z z' u
  have hA0 : ∀ (u : ℝ) (z' : Phase),0 ≤ iq_Ac K φ a c e z z' u := fun u z'=>iq_Ac_nonneg K φ a c e z z' u
  have hGi := ic_Gb_int (c:=c) (e:=e) hε (k1:=256*B*(K:ℝ)^2/ε) (k2:=16*B*(K:ℝ)^2) (by positivity) (by positivity)
  have hYsq := iq_sq_fubini (RepulsiveChaos.markLaw f a) (Ioc c e) (fun u z'=>iq_Ac K φ a c e z z' u)
    (fun u z'=>hA0 u z') (fun u z'=>hAM u z') hAm
    (fun p : ℝ×ℝ=>(if |p.1-p.2|<ε then 256*B*(K:ℝ)^2/ε else 0)+16*B*(K:ℝ)^2*(if ε≤|p.1-p.2| then |p.1-p.2|⁻¹ else 0)) hGi
    (iq_G_ae hf hφ hB H2 ha hc he hε hK2 hl z)
  have hprod := ic_prod_bound (c:=c) (e:=e) hε hεl (k1:=256*B*(K:ℝ)^2/ε) (k2:=16*B*(K:ℝ)^2) (by positivity) (by positivity)
  have hL0 : 0<e-c := by linarith
  have hlog : Real.log ((e-c)/ε)≤|Real.log ε| := by
    rw [Real.log_div hL0.ne' hε.ne']
    linarith [Real.log_nonpos hL0.le hl1,neg_le_abs (Real.log ε)]
  have hS := hprod.trans (iq_S_bound hB (Nat.cast_nonneg K) hε hL0 hlog)
  let Y := fun z'=>∫ u in Ioc c e,iq_Ac K φ a c e z z' u
  have hYi : Integrable (fun z'=>Y z'^2) (RepulsiveChaos.markLaw f a) := iq_Y_sq_int (μ:=RepulsiveChaos.markLaw f a) hce.le hAm hAM hA0
  calc
    _ ≤ ∫ z',2*(e-c)^2+2*Y z'^2 ∂(RepulsiveChaos.markLaw f a) :=
      integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) ((integrable_const _).add (hYi.const_mul _))
        (ae_of_all _ fun w=>by change (e-c+Y w)^2≤2*(e-c)^2+2*Y w^2; nlinarith [sq_nonneg (e-c-Y w)])
    _ = 2*(e-c)^2+2*∫ z',Y z'^2 ∂(RepulsiveChaos.markLaw f a) := by
      rw [integral_add (integrable_const _) (hYi.const_mul _),integral_const,integral_const_mul]; simp
    _ ≤ _ := by
      have hh := iq_arith hB (Nat.cast_nonneg K) hK3 (abs_nonneg _) hL0 hl1 (show (0:ℝ)≤1 by norm_num)
        (S:=∫ z',Y z'^2 ∂(RepulsiveChaos.markLaw f a)) (hYsq.trans hS)
      simpa only [one_pow,mul_one,one_mul] using hh

end ChaosF.Proofs
