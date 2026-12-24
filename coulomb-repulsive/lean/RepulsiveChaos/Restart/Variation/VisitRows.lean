module

public import RepulsiveChaos.Restart.Shell.Taylor.ShellAssembly
public import RepulsiveChaos.Restart.Variation.Assembly.Measurable
public import RepulsiveChaos.Infra.Product
public import RepulsiveChaos.Likelihood.Identity
public import RepulsiveChaos.Likelihood.Outer.GradBounds
public import RepulsiveChaos.Likelihood.Stop

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- (VT1) Visit rows on a retained list `S₀` (`omit_rows` for `U = I/(B(1+m))`: `I ≤ B` by ST2, `N ∫ I ≤ B m ≤ B(1+m)` by ST3, `θ = 1/6 - δ/8`
so that `N^θ = likelihoodScale`; `S₀ = univ \ removed`).  The bound is for ALL centres of `S₀`, including after further deletion. -/
theorem visit_row_list (δ σ T pad Cdata cdata Csh a₀ ball : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀)
    (hCsh : 0 < Csh) (hball : 4 ≤ ball) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (b : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh →
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧ ∀ Z ∈ G,
        ∃ S₀ : Finset (Fin N), ((N-S₀.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
          ∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), shellVisit δ N late sh.r ball φ b (Z i) (Z j)) ≤
            C*logScale N^K*(1+shellMass δ N late sh.r) := by
  obtain ⟨Co, hCo, K, No, hOmit⟩ :=
    omit_rows (α := Phase) (1/6-δ/8) a₀ 1 0 (by linarith) ha₀ one_pos
  obtain ⟨B₁, hB₁, N₁, hV⟩ :=
    shell_visit_and_primitive_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball hball
  obtain ⟨B₂, hB₂, N₂, hM⟩ :=
    shell_visit_mean δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball (by linarith)
  obtain ⟨Nm, hm⟩ := VariationAssembly.shell_visit_measurable δ σ T pad Cdata cdata Csh
    hδ hδ' hσ hσ' hCsh ball
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = max B₁ B₂ := ⟨_, rfl⟩
  have hB1c : B₁ ≤ Bc := by rw [hBc]; exact le_max_left _ _
  have hB2c : B₂ ≤ Bc := by rw [hBc]; exact le_max_right _ _
  have hBc0 : 0 < Bc := lt_of_lt_of_le hB₁ hB1c
  refine ⟨(Bc+1)*Co, mul_pos (by linarith) hCo, K, max No (max N₁ (max N₂ Nm)), ?_⟩
  intro N f φ b late sh hN hS
  obtain ⟨ha1, ha2, ha3, ha5⟩ : No ≤ N ∧ N₁ ≤ N ∧ N₂ ≤ N ∧ Nm ≤ N := by
    simpa only [max_le_iff] using hN
  have hf := hS.data
  have hφ := hS.flow.1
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
  have hL0 : 0 ≤ logScale N ^ K := pow_nonneg (by linarith) K
  have hm0 : 0 ≤ shellMass δ N late sh.r := shell_mass_nonneg δ N late sh.r
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Bc * (1 + shellMass δ N late sh.r) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact mul_pos hBc0 (by linarith)
  have hcne : c ≠ 0 := hc0.ne'
  have hNne : (N:ℝ) ≠ 0 := hN0.ne'
  have hBcc : Bc ≤ c := by rw [hc]; nlinarith
  have hUmeas : Measurable (Function.uncurry fun z z' : Phase =>
      shellVisit δ N late sh.r ball φ b z z' / c) := by
    have h := (hm N f φ b late sh ha5 hS).div_const c
    exact h
  have hUsup : ∀ z z' : Phase, 0 ≤ shellVisit δ N late sh.r ball φ b z z' / c ∧
      shellVisit δ N late sh.r ball φ b z z' / c ≤ 1 := by
    intro z z'
    obtain ⟨h0, h1, -⟩ := hV N f φ b late sh ha2 hS z z'
    exact ⟨div_nonneg h0 hc0.le, (div_le_one hc0).2 (h1.trans (hB1c.trans hBcc))⟩
  have hUmean : ∀ z : Phase, (N:ℝ) * (∫ z', shellVisit δ N late sh.r ball φ b z z' / c ∂markLaw f b)
      ≤ 1 * logScale N ^ (0:ℕ) := by
    intro z
    obtain ⟨-, hint⟩ := hM N f φ b late sh ha3 hS z
    rw [integral_div, pow_zero, mul_one]
    calc (N:ℝ) * ((∫ z', shellVisit δ N late sh.r ball φ b z z' ∂markLaw f b) / c)
        ≤ (N:ℝ) * ((B₂ * shellMass δ N late sh.r / N) / c) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hint hc0.le) hN0.le
      _ = B₂ * shellMass δ N late sh.r / c := by field_simp
      _ ≤ 1 := by
          rw [div_le_one hc0, hc]
          nlinarith [mul_le_mul_of_nonneg_right hB2c hm0]
  obtain ⟨removed, hrm, G, hGm, hGp, hRows⟩ :=
    hOmit N ha1 hN2 (markLaw f b) (fun z z' => shellVisit δ N late sh.r ball φ b z z' / c)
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
    unfold likelihoodScale
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hBc0.le hCo.le) hL0) hNθ]
  · intro i _
    have hset : ((removed Z)ᶜ).filter (fun j => j ≠ i) =
        Finset.univ.filter (fun j => j ≠ i ∧ j ∉ removed Z) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      exact and_comm
    have hU : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ removed Z),
        shellVisit δ N late sh.r ball φ b (Z i) (Z j) / c ≤ Co * logScale N ^ K := hrow i
    have hsum : ∑ j ∈ ((removed Z)ᶜ).filter (fun j => j ≠ i), shellVisit δ N late sh.r ball φ b (Z i) (Z j)
        = c * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ removed Z),
            shellVisit δ N late sh.r ball φ b (Z i) (Z j) / c := by
      rw [hset, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      field_simp
    rw [hsum]
    have hL' := mul_le_mul_of_nonneg_left hU hc0.le
    have hfin : c * (Co * logScale N ^ K) ≤
        (Bc+1) * Co * logScale N ^ K * (1 + shellMass δ N late sh.r) := by
      rw [hc]
      nlinarith [mul_nonneg (mul_nonneg hCo.le hL0) (by linarith : (0:ℝ) ≤ 1 + shellMass δ N late sh.r)]
    exact hL'.trans hfin

end RepulsiveChaos
