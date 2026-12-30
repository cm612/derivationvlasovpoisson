module

public import RieszChaos.ProofsB.InfoData.VariantFiniteLocalGrid
public import RieszChaos.ProofsB.InfoData.VariantAffinityModulus
public import RieszChaos.ProofsB.InfoGram.MidGrid


/-! # The finite theorem from its exact polynomial averaged-affinity input -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Exact cost of the polynomial observation mesh. -/
private theorem w1_variant_grid_mesh_price (N P C : ℝ) (hN : 0 < N) :
    C * Real.sqrt (N*(N ^ (-4*P-4))) = C*(N ^ (-2*P-3/2)) := by
  congr 1
  nth_rw 1 [← Real.rpow_one N]
  rw [← Real.rpow_add hN, Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
  congr 1
  ring

/-- The polynomial posterior gain yields one finite-regularity datum,
simultaneously for both reference laws and all times in the middle
interval. The only inputs are the law, averaged gain and affinity modulus. -/
theorem w1_variant_finite_of_polynomial_mean_no_modulus (M : ℕ) (P : ℝ) (hP : 1 ≤ P)
    {T : ℝ} (hT : 0 < T) {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} (L : W1VariantFiniteLaw M T α ρ χ)
    (hM : 1≤M) (hχ : VariantTailCutoff χ) (hα : ∀ N≥2,1<α N ∧ α N≤2)
    (hρ : ∀ N≥2,0≤ρ N) (A : ℝ) (hA : 0<A)
    (hMeas : letI : MeasurableSpace L.Ω := L.mΩ
      ∀ N (i : FixedQChoice × ℝ), Measurable (fun ω =>
        variantDatumAffinity (L.datum ω) N i.1 i.2))
    (hMean : ∀ᶠ N in atTop, ∀ choice : FixedQChoice, ∀ t ∈ fixedMidTimeInterval T,
      (∫⁻ ω, ENNReal.ofReal (variantDatumAffinity (L.datum ω) N choice t) ∂L.μ) ≤
        ENNReal.ofReal (A*(N:ℝ)^(-10*P-10))) :
    ∃ (T' C' : ℝ) (x : VariantDatumRaw) (N₀ : ℕ),
      0 < C' ∧ IsFiniteVariantDatum M T' α ρ χ x ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        variantDatumEventSupProbability x T' N choice (P*Real.log (N:ℝ)) ≤ C'*(N:ℝ)^(-P) := by
  classical
  let δ (N : ℕ) := ((N+1:ℕ):ℝ)^(-4*P-4)
  let ε (N : ℕ) := ((N+1:ℕ):ℝ)^(-2*P)
  have hδ (N) : 0 < δ N := Real.rpow_pos_of_pos (by positivity) _
  have hε (N) : 0 < ε N := Real.rpow_pos_of_pos (by positivity) _
  choose G hGi hGc hG using fun N => infoGram_mid_grid T (δ N) hT (hδ N)
  let D := A*2^(2*P)
  let p (N : ℕ) (_ : FixedQChoice × ℝ) := ENNReal.ofReal (D*(N:ℝ)^(-8*P-10))
  obtain ⟨n,hn⟩ := eventually_atTop.mp hMean
  have hmod : ∀ᵐ ω ∂L.μ,∃ C : ℝ,0≤C ∧ ∀ᶠ N in atTop,∀ choice : FixedQChoice,
      ∀ t∈fixedMidTimeInterval T,∀ s∈G N,
        |variantDatumAffinity (L.datum ω) N choice t-variantDatumAffinity (L.datum ω) N choice s|≤
          C*Real.sqrt (N*|t-s|) := by
    filter_upwards [L.datum_ae] with ω hω
    obtain ⟨C,hC,hb⟩ := w1_variant_affinity_modulus hω hM hχ hα hρ
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
    intro choice t ht s hs
    have hu := hGi N s hs
    exact hb choice N hN t s ⟨by linarith [ht.1,hT],ht.2⟩ ⟨by linarith [hu.1,hT],hu.2⟩
  refine w1_variant_finite_from_grid_means_local_mod M P L G δ ε hε hG ?_
    hmod hMeas p (n+1) ?_ ?_
  · intro C hC
    have hlim : Tendsto (fun N : ℕ => (N:ℝ)^(-(P/2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < P/2 by linarith)).comp tendsto_natCast_atTop_atTop
    have hbound := hlim.eventually (gt_mem_nhds (show (0:ℝ) < (1+C)⁻¹ by positivity))
    filter_upwards [eventually_ge_atTop (1:ℕ),hbound] with N hN hsmall
    have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hpN : (0:ℝ) < N := by linarith
    have hle : (N:ℝ) ≤ ((N+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ N
    have h₁ : ε N ≤ (N:ℝ)^(-2*P) := Real.rpow_le_rpow_of_nonpos hpN hle (by linarith)
    have h₂ : δ N ≤ (N:ℝ)^(-4*P-4) := Real.rpow_le_rpow_of_nonpos hpN hle (by linarith)
    have h₃ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left h₂ hpN.le)) hC
    rw [w1_variant_grid_mesh_price _ P C hpN] at h₃
    have h₄ : (N:ℝ)^(-2*P-3/2) ≤ (N:ℝ)^(-2*P) :=
      Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
    calc
      _ ≤ (N:ℝ)^(-2*P) + C*(N:ℝ)^(-2*P) :=
        add_le_add h₁ (h₃.trans (mul_le_mul_of_nonneg_left h₄ hC))
      _ = ((1+C)*(N:ℝ)^(-(P/2)))*(N:ℝ)^(-(3*P/2)) := by
        rw [mul_assoc,← Real.rpow_add hpN,show -(P/2)+ -(3*P/2) = -2*P by ring]
        ring
      _ ≤ _ := by
        apply mul_le_of_le_one_left (Real.rpow_nonneg hpN.le _)
        have he : (N:ℝ)^(-(P/2)) ≤ 1/(1+C) := by simpa only [one_div] using hsmall.le
        exact (mul_comm _ _).le.trans ((le_div_iff₀ (by positivity : 0 < 1+C)).mp he)
  · intro N hN i hi
    have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hpN : (0:ℝ) < N := by linarith
    have hs := hGi N i.2 (Finset.mem_product.mp hi).2
    have he : (N:ℝ)^(-2*P) ≤ 2^(2*P)*ε N := by
      have hNplus : (((N+1:ℕ):ℝ)) ≤ 2*(N:ℝ) := by push_cast; linarith
      have h := Real.rpow_le_rpow_of_nonpos (by positivity : (0:ℝ) < ((N+1:ℕ):ℝ))
        hNplus (show -2*P ≤ 0 by linarith)
      rw [Real.mul_rpow (by norm_num) hpN.le,show -2*P = -(2*P) by ring,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at h
      have g := (inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (2*P))).mp h
      change (N:ℝ)^(-2*P) ≤ 2^(2*P)*((N+1:ℕ):ℝ)^(-2*P)
      rw [show -2*P = -(2*P) by ring]
      exact g
    refine (hn N (by omega) i.1 i.2 hs).trans ?_
    unfold p
    rw [← ENNReal.ofReal_mul (hε N).le]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = A*((N:ℝ)^(-2*P)*(N:ℝ)^(-8*P-10)) := by
        rw [← Real.rpow_add hpN]; congr 2; ring
      _ ≤ A*((2^(2*P)*ε N)*(N:ℝ)^(-8*P-10)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hpN.le _)) hA.le
      _ = _ := by dsimp [D]; ring
  · let F := (Fintype.card FixedQChoice : ℝ)
    let B := F*D*(T*2^(4*P+3)+3)
    have hB : 0 ≤ B := by dsimp [B,F,D]; positivity
    have hterm (N : ℕ) : (∑ i ∈ (Finset.univ : Finset FixedQChoice) ×ˢ G N, p N i) ≤
        ENNReal.ofReal (B*(N:ℝ)^(-4*P-6)) := by
      by_cases hN : N = 0
      · subst N
        have hz : (-(8*P)-10 : ℝ) ≠ 0 := by linarith
        simp [p,show -8*P-10 = -(8*P)-10 by ring,Real.zero_rpow hz]
      have hpN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
      have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have hNplus : ((N+1:ℕ):ℝ) ≤ 2*(N:ℝ) := by push_cast; linarith
      have hGC : ((G N).card:ℝ) ≤ (T*2^(4*P+3)+3)*(N:ℝ)^(4*P+4) := by
        have ξ : T/(2*δ N) = (T/2)*(((N+1:ℕ):ℝ)^(4*P+4)) := by
          dsimp [δ]
          rw [show -4*P-4 = -(4*P+4) by ring,Real.rpow_neg (by positivity : (0:ℝ) ≤ ((N+1:ℕ):ℝ))]
          rw [div_eq_mul_inv,mul_inv,inv_inv]
          ring
        have Q := hGc N
        rw [ξ] at Q
        have he := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ ((N+1:ℕ):ℝ)) hNplus
          (by linarith : 0 ≤ 4*P+4)
        rw [Real.mul_rpow (by norm_num) hpN.le] at he
        have hge : 1 ≤ (N:ℝ)^(4*P+4) := Real.one_le_rpow hN₁ (by linarith)
        have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ T/2 by positivity)
        have nex : (2:ℝ)^(4*P+4) = 2*2^(4*P+3) := by
          rw [show 4*P+4 = 1+(4*P+3) by ring,Real.rpow_add (by norm_num),Real.rpow_one]
        rw [nex] at hh
        nlinarith
      simp only [p,Finset.sum_const,nsmul_eq_mul,Finset.card_product,Finset.card_univ]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      have H := mul_le_mul_of_nonneg_right hGC
        (show 0 ≤ (F*D)*(N:ℝ)^(-8*P-10) by dsimp [F,D]; positivity)
      have he : (N:ℝ)^(4*P+4)*(N:ℝ)^(-8*P-10) = (N:ℝ)^(-4*P-6) := by
        rw [← Real.rpow_add hpN]; congr 1; ring
      dsimp [B]
      calc
        _ ≤ ((T*2^(4*P+3)+3)*(N:ℝ)^(4*P+4))*((F*D)*(N:ℝ)^(-8*P-10)) := by
          convert H using 1 <;> ring
        _ = _ := by rw [← he]; ring
    have hs : Summable (fun N : ℕ => B*(N:ℝ)^(-4*P-6)) :=
      (Real.summable_nat_rpow.mpr (show -4*P-6 < -1 by linarith)).mul_left B
    exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hterm)

end RieszChaos.ProofsB
