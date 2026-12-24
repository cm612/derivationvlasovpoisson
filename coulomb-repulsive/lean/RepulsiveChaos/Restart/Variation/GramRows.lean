module

public import RepulsiveChaos.Restart.Shell.Taylor.GramBounds
public import RepulsiveChaos.Restart.Shell.Taylor.GradMeas
public import RepulsiveChaos.Restart.Variation.SignedEvent
public import RepulsiveChaos.Restart.Variation.SignedFibre
public import RepulsiveChaos.Infra.Product
public import RepulsiveChaos.Likelihood.Identity
public import RepulsiveChaos.Likelihood.Outer.GradBounds
public import RepulsiveChaos.Likelihood.Stop

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- (VT2) Gram rows on a retained list, diagonal included (`omit_rows` for `U = Γ/(coreM σ³ + σ⁴)`; `Γ ≤ C coreM σ³`, `N ∫ Γ ≤ C σ⁴` by GG4, `σ = lagEnd`). -/
theorem gram_row_list (δ σ T pad Cdata cdata Csh a₀ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) (hCsh : 0 < Csh) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (b : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh →
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧ ∀ Z ∈ G,
        ∃ S₀ : Finset (Fin N), ((N-S₀.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
          ∀ i ∈ S₀, (∑ j ∈ S₀,
            gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) (Z i) (Z j)) ≤
            C*logScale N^K*(coreM δ N*(lagEnd δ N late)^3+(lagEnd δ N late)^4) := by
  obtain ⟨Co, hCo, K, No, hOmit⟩ :=
    omit_rows (α := Phase) (1/6-δ/8) a₀ 1 0 (by linarith) ha₀ one_pos
  obtain ⟨C, hC, N₁, hG⟩ := shell_gradient_gram_bounds δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨Nm, hm⟩ := shellGradient_measurable δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  refine ⟨(C+1)*(Co+1), mul_pos (by linarith) (by linarith), K, max No (max N₁ Nm), ?_⟩
  intro N f φ b late sh hN hS
  obtain ⟨ha1, ha2, ha3⟩ : No ≤ N ∧ N₁ ≤ N ∧ Nm ≤ N := by
    simpa only [max_le_iff] using hN
  have hf := hS.data
  have hT0 : 0 < T := hf.T_pos
  have hP : 0 < pad := hf.pad_pos
  have ht0 : 0 ≤ b := hS.time.1
  have htT : b ≤ T := hS.time.2
  have htw : b ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  haveI : IsProbabilityMeasure (markLaw f b) := (markLaw_facts hf b htw).1
  have hN2 : 2 ≤ N := hS.two_le
  have hNpos : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0:ℝ) < N := by linarith
  have hL : 1 ≤ logScale N := outer_logScale_one_le hN2
  have hLk : 1 ≤ logScale N ^ K := one_le_pow₀ hL
  have hL0 : 0 ≤ logScale N ^ K := by linarith
  obtain ⟨-, -, hsup, hrowall⟩ := hG N f φ b late sh ha2 hS
  have hσpos : 0 < lagEnd δ N late := by
    unfold lagEnd avgTau radiusR
    split_ifs <;> exact Real.rpow_pos_of_pos hN0 _
  have hM0 : 0 ≤ coreM δ N := by
    unfold coreM charge coreRadius
    positivity
  obtain ⟨Den, hDen⟩ : ∃ D : ℝ, D = coreM δ N * (lagEnd δ N late)^3 + (lagEnd δ N late)^4 :=
    ⟨_, rfl⟩
  have hMs : 0 ≤ coreM δ N * (lagEnd δ N late)^3 :=
    mul_nonneg hM0 (pow_nonneg hσpos.le 3)
  have hσ4pos : 0 < (lagEnd δ N late)^4 := pow_pos hσpos 4
  have hDenpos : 0 < Den := by rw [hDen]; linarith
  have hσ4 : (lagEnd δ N late)^4 ≤ Den := by rw [hDen]; linarith
  have hCD : 0 < C*Den := mul_pos hC hDenpos
  have hCne : C ≠ 0 := hC.ne'
  have hsupU : ∀ z z' : Phase,
      gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) z z' ≤ C*Den := by
    intro z z'
    have h4 : 0 ≤ C * (lagEnd δ N late)^4 := mul_nonneg hC.le (pow_nonneg hσpos.le 4)
    have h := hsup z z'
    rw [hDen]
    nlinarith [h, h4]
  have hUmeas : Measurable (Function.uncurry fun z z' : Phase =>
      gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) z z' / (C*Den)) := by
    have hgm : Measurable (Function.uncurry (shellGradient δ N late sh f φ b)) :=
      hm N f φ b late sh ha3 hS
    have hΓm : Measurable (fun p : Phase × Phase =>
        gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) p.1 p.2) :=
      measurable_gradGram N (markLaw f b) _ hgm
    have h := hΓm.div_const (C*Den)
    exact h
  have hUsup : ∀ z z' : Phase,
      0 ≤ gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) z z' / (C*Den) ∧
      gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) z z' / (C*Den) ≤ 1 := by
    intro z z'
    exact ⟨div_nonneg (gradGram_nonneg (N := N) _ _ z z') hCD.le,
      (div_le_one hCD).2 (hsupU z z')⟩
  have hUmean : ∀ z : Phase,
      (N:ℝ) * (∫ z', gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) z z' / (C*Den)
        ∂markLaw f b) ≤ 1 * logScale N ^ (0:ℕ) := by
    intro z
    have hmean := (hrowall z).2
    rw [integral_div, pow_zero, mul_one]
    calc (N:ℝ) * ((∫ z', gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) z z'
            ∂markLaw f b) / (C*Den))
        = ((N:ℝ) * ∫ z', gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) z z'
            ∂markLaw f b) / (C*Den) := by ring
      _ ≤ (C * (lagEnd δ N late)^4) / (C*Den) := div_le_div_of_nonneg_right hmean hCD.le
      _ = (lagEnd δ N late)^4 / Den := mul_div_mul_left _ _ hCne
      _ ≤ 1 := (div_le_one hDenpos).2 hσ4
  obtain ⟨removed, hrm, G, hGm, hGp, hRows⟩ :=
    hOmit N ha1 hN2 (markLaw f b)
      (fun z z' => gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) z z' / (C*Den))
      hUmeas hUsup hUmean
  refine ⟨G, ⟨hGm, ?_⟩, ?_⟩
  · change productLaw f b N Gᶜ ≤ ENNReal.ofReal (1*Real.exp (-a₀*likelihoodScale δ N))
    rw [(markLaw_facts hf b htw).2 N]
    simpa only [likelihoodScale, one_mul] using hGp
  intro Z hZ
  obtain ⟨hc1, hrow⟩ := hRows Z hZ
  have hle : (removed Z).card ≤ N := by simpa using Finset.card_le_univ (removed Z)
  refine ⟨(removed Z)ᶜ, ?_, ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin, Nat.sub_sub_self hle]
    have hNθ : 0 ≤ (N:ℝ)^(1/6-δ/8) := by positivity
    have hK : (0:ℝ) ≤ C*Co+C+1 := by nlinarith [mul_nonneg hC.le hCo.le]
    unfold likelihoodScale
    nlinarith [mul_nonneg (mul_nonneg hK hL0) hNθ]
  · intro i hi
    have hset : ((removed Z)ᶜ).erase i = Finset.univ.filter (fun j => j ≠ i ∧ j ∉ removed Z) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsplit : ∑ j ∈ (removed Z)ᶜ, gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) (Z i) (Z j)
        = gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) (Z i) (Z i) +
          ∑ j ∈ ((removed Z)ᶜ).erase i, gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) (Z i) (Z j) :=
      (Finset.add_sum_erase _ _ hi).symm
    have hUsum : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ removed Z),
        gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) (Z i) (Z j) / (C*Den)
        ≤ Co * logScale N ^ K := hrow i
    have hΓsum : ∑ j ∈ ((removed Z)ᶜ).erase i, gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) (Z i) (Z j)
        = (C*Den) * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ removed Z),
            gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) (Z i) (Z j) / (C*Den) := by
      rw [hset, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      field_simp
    have hoff := mul_le_mul_of_nonneg_left hUsum hCD.le
    have hdiag := hsupU (Z i) (Z i)
    have hfin : C*Den + C*Den*(Co*logScale N ^ K) ≤
        (C+1)*(Co+1)*logScale N ^ K * Den := by
      nlinarith [mul_nonneg (mul_nonneg hC.le (sub_nonneg.2 hLk)) hDenpos.le,
        mul_nonneg (mul_nonneg hCo.le hL0) hDenpos.le, mul_nonneg hL0 hDenpos.le]
    rw [hsplit, hΓsum, ← hDen]
    linarith [hdiag, hoff, hfin]

end RepulsiveChaos
