module

public import RepulsiveChaos.Restart.Variation.Assembly.Defs
public import RepulsiveChaos.Restart.Variation.Assembly.ShellFacts
public import RepulsiveChaos.Restart.Shell.Taylor.GramBounds
public import RepulsiveChaos.Restart.Shell.Taylor.MeanZero
public import RepulsiveChaos.Restart.Shell.Taylor.GradMeas
public import RepulsiveChaos.Restart.Shell.Symm
public import RepulsiveChaos.Restart.Rest.Coefficient.Uniform
public import RepulsiveChaos.Restart.Variation.VisitRows
public import RepulsiveChaos.Restart.Variation.GramRows
public import RepulsiveChaos.Restart.Variation.RepeatedSource
public import RepulsiveChaos.Likelihood.Outer.ExteriorProof
public import RepulsiveChaos.Likelihood.Outer.GradBounds

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set Finset Classical

/-- Shift of confidence: `SampleGood c C` gives `SampleGood (c - k) 1` once `C ≤ exp (k L)`. -/
lemma sampleGood_shift {N : ℕ} (δ c C k : ℝ) (μ : Measure (Config N)) (G : Set (Config N))
    (h : SampleGood δ c C μ G) (hCk : C ≤ Real.exp (k * likelihoodScale δ N)) :
    SampleGood δ (c - k) 1 μ G := by
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have e : Real.exp (-(c - k) * likelihoodScale δ N) =
      Real.exp (-c * likelihoodScale δ N) * Real.exp (k * likelihoodScale δ N) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [one_mul, e]
  calc C * Real.exp (-c * likelihoodScale δ N)
      ≤ Real.exp (k * likelihoodScale δ N) * Real.exp (-c * likelihoodScale δ N) :=
        mul_le_mul_of_nonneg_right hCk (Real.exp_nonneg _)
    _ = Real.exp (-c * likelihoodScale δ N) * Real.exp (k * likelihoodScale δ N) := mul_comm _ _

/-- Complement cardinalities: `N - |S ∩ A ∩ B| ≤ (N - |S|) + (N - |A|) + (N - |B|)`. -/
lemma card_inter3_le {N : ℕ} (S A B : Finset (Fin N)) :
    N - (S ∩ A ∩ B).card ≤ (N - S.card) + (N - A.card) + (N - B.card) := by
  have key : ∀ X : Finset (Fin N), N - X.card = Xᶜ.card := fun X => by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [key, key, key, key]
  have hsub : (S ∩ A ∩ B)ᶜ ⊆ Sᶜ ∪ Aᶜ ∪ Bᶜ := by
    intro x hx
    simp only [Finset.mem_compl, Finset.mem_inter, Finset.mem_union] at *
    tauto
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (Sᶜ ∪ Aᶜ) Bᶜ
  have h3 := Finset.card_union_le Sᶜ Aᶜ
  omega

/-- Monotone scaling of a constant times a power of `s ≥ 1` times a nonnegative factor. -/
lemma scale_le (s C₁ C₂ X : ℝ) (K₁ K₂ : ℕ) (hs : 1 ≤ s) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂)
    (hK : K₁ ≤ K₂) (hX : 0 ≤ X) : C₁ * s ^ K₁ * X ≤ C₂ * s ^ K₂ * X := by
  have hp : s ^ K₁ ≤ s ^ K₂ := pow_le_pow_right₀ hs hK
  have h1 : C₁ * s ^ K₁ ≤ C₂ * s ^ K₂ :=
    mul_le_mul hC hp (pow_nonneg (by linarith) _) (hC₁.trans hC)
  exact mul_le_mul_of_nonneg_right h1 hX

/-- `4 ≤ exp (2 L)` for `L ≥ 1`. -/
lemma four_le_exp_two_mul {L : ℝ} (hL : 1 ≤ L) : (4:ℝ) ≤ Real.exp (2 * L) := by
  have h1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 : Real.exp 2 ≤ Real.exp (2 * L) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

/-- `1 ≤ exp (L)` for `L ≥ 1`. -/
lemma one_le_exp_mul {L : ℝ} (hL : 1 ≤ L) : (1:ℝ) ≤ Real.exp (1 * L) := by
  have h1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 : Real.exp 1 ≤ Real.exp (1 * L) := Real.exp_le_exp.2 (by linarith)
  linarith

/-- Intersection of two sample-good events at the same confidence (constants add). -/
lemma sampleGood_inter_same {N : ℕ} (δ c C D : ℝ) (μ : Measure (Config N)) (G H : Set (Config N))
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hp : 0 ≤ likelihoodScale δ N)
    (hG : SampleGood δ c C μ G) (hH : SampleGood δ c D μ H) :
    SampleGood δ c (C + D) μ (G ∩ H) := by
  have h := outer_sampleGood_inter hC hD hp hG hH
  rwa [min_self] at h

/-- Choice of a witness on a set. -/
lemma choose_on_set {α β : Type*} [Nonempty β] {G : Set α} {P : α → β → Prop}
    (h : ∀ x ∈ G, ∃ y, P x y) : ∃ S : α → β, ∀ x ∈ G, P x (S x) := by
  have h' : ∀ x, ∃ y, x ∈ G → P x y := fun x => by
    by_cases hx : x ∈ G
    · obtain ⟨y, hy⟩ := h x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨Classical.arbitrary β, fun h => absurd h hx⟩
  choose S hS using h'
  exact ⟨S, fun x hx => hS x hx⟩

/-- (VD7) `classCoef` and `classWeight` depend on `Z|_{I_κ}` only. -/
theorem class_dep {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b K₀ : ℝ) (κ : Fin N → Bool) (Z Z' : Config N) (i : Fin N)
    (h : ∀ k ∈ colourT κ, Z k = Z' k) :
    classCoef δ σ back ell bound f φ a b κ Z i = classCoef δ σ back ell bound f φ a b κ Z' i ∧
    classWeight δ σ back ell bound f φ a b K₀ κ Z i = classWeight δ σ back ell bound f φ a b K₀ κ Z' i := by
  have hdep : κ i = true → coefficient δ σ back ell bound f φ a b Z (colourT κ) i =
      coefficient δ σ back ell bound f φ a b Z' (colourT κ) i := by
    intro hi
    have hZi : Z i = Z' i := h i (by simp [colourT, hi])
    unfold coefficient
    rw [hZi]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [h j (Finset.mem_filter.1 hj).1]
  refine ⟨?_, ?_⟩
  · unfold classCoef
    by_cases hi : κ i = true
    · rw [if_pos hi, if_pos hi, hdep hi]
    · rw [if_neg hi, if_neg hi]
  · unfold classWeight
    by_cases hi : κ i = true
    · rw [if_pos hi, if_pos hi, hdep hi]
    · rw [if_neg hi, if_neg hi]

/-- (VF0) The constants and `N₀` of `VTShellFacts` for `ball ≥ 8`. -/
theorem vt_shell_facts (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ Bg Bm Cgg BI : ℝ, 0 < Bg ∧ 0 < Bm ∧ 0 < Cgg ∧ 0 < BI ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ)
      (φ : ℝ → ℝ → Phase → Phase) (b : ℝ) (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh →
      VTShellFacts δ N late sh f φ b ball Bg Bm Cgg BI := by
  obtain ⟨Bg, hBg, Nv, hv⟩ := gradient_visit_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball hball
  obtain ⟨Cgg, hCgg, Ng, hg⟩ := shell_gradient_gram_bounds δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨Nm, hm⟩ := shellGradient_measurable δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨Nz, hz⟩ := shellGradient_mean_zero δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨Bi, hBi, Ni, hi⟩ := shell_visit_and_primitive_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ'
    hCsh ball (by linarith)
  obtain ⟨Bm, hBm, Nb, hb⟩ := costClamp_facts δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball (by linarith)
  obtain ⟨Nc, hc⟩ := costClamp_measurable δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball
  refine ⟨Bg, Bm, Cgg, Bi, hBg, hBm, hCgg, hBi,
    max (max (max Nv Ng) (max Nm Nz)) (max (max Ni Nb) Nc), ?_⟩
  intro N f φ b late sh hN hS
  have hNv : Nv ≤ N := by simp only [max_le_iff] at hN; omega
  have hNg : Ng ≤ N := by simp only [max_le_iff] at hN; omega
  have hNm : Nm ≤ N := by simp only [max_le_iff] at hN; omega
  have hNz : Nz ≤ N := by simp only [max_le_iff] at hN; omega
  have hNi : Ni ≤ N := by simp only [max_le_iff] at hN; omega
  have hNb : Nb ≤ N := by simp only [max_le_iff] at hN; omega
  have hNc : Nc ≤ N := by simp only [max_le_iff] at hN; omega
  obtain ⟨hA, hB, hC, hD⟩ := hb N f φ b late sh hNb hS
  have hgG := (hg N f φ b late sh hNg hS).1
  refine ⟨hm N f φ b late sh hNm hS, fun z => (hz N f φ b late sh hNz hS z).2,
    fun z z' => ?_, fun z z' => hv N f φ b late sh hNv hS z z', fun z z' => (hi N f φ b late sh hNi hS z z').1,
    fun z z' => (hi N f φ b late sh hNi hS z z').2.1, fun z z' => shellVisit_symm δ N late sh.r ball φ b z z',
    hc N f φ b late sh hNc hS, fun z z' => (hA z z').1, fun z z' s => (hA z z').2 s, hB, hC, hD⟩
  have h := hgG z z'
  rw [mul_div_assoc] at h
  exact h

/-- (VF1) The retained list and the colouring-independent events (`ball' ≥ 8`). -/
theorem vt11_base_events (δ σ T pad Cdata cdata a₀ Csh ball' : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) (hCsh : 0 < Csh) (hball : 8 ≤ ball') :
    ∃ B Cb : ℝ, 0 < B ∧ 0 < Cb ∧ ∃ (Kb N₀ : ℕ), ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ)
      (back late : Bool) (sh : RestartShell), N₀ ≤ N →
      VTSetting δ σ T pad Cdata cdata Csh tuning N f φ a b sh →
      ∃ (G₀ : Set (Config N)) (GJ : Finset (Fin N) → Set (Config N)) (S₀ : Config N → Finset (Fin N)),
        SampleGood δ (a₀+1) 1 (productLaw f b N) G₀ ∧
        (∀ J, SampleGood δ (a₀+2) 1 (productLaw f b N) (GJ J)) ∧
        ∀ Z ∈ G₀, VTBase δ σ f φ a b back late sh ball' B Cb Kb GJ Z (S₀ Z) := by
  obtain ⟨B, Ccu, hB, hCcu, Kcu, Ncu, hCU⟩ :=
    RestartRest.clipped_coefficient_uniform δ σ T pad Cdata cdata (a₀+3) 1 tuning ht hδ hδ' hσ hσ'
      (by linarith) one_pos
  obtain ⟨C1, hC1, K1, N1, hV1⟩ :=
    visit_row_list δ σ T pad Cdata cdata Csh (a₀+3) ball' hδ hδ' hσ hσ' (by linarith) hCsh (by linarith)
  obtain ⟨C2, hC2, K2, N2, hG2⟩ :=
    gram_row_list δ σ T pad Cdata cdata Csh (a₀+3) hδ hδ' hσ hσ' (by linarith) hCsh
  obtain ⟨C10, hC10, K10, N10, hV10⟩ :=
    repeated_source_sum δ σ T pad Cdata cdata Csh (a₀+3) ball' B hδ hδ' hσ hσ' (by linarith) hCsh
      (by linarith) hB C1 K1 hC1
  obtain ⟨B2, hB2, N3, hV2⟩ :=
    shell_visit_and_primitive_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball' (by linarith)
  obtain ⟨Ne, hNe⟩ := shell_ell_range δ σ Csh hδ hδ'
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = Ccu + C1 + C2 + C10 := ⟨_, rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = 3 * Cs := ⟨_, rfl⟩
  have hCcCs : Ccu ≤ Cs := by rw [hCs]; linarith
  have hC1Cs : C1 ≤ Cs := by rw [hCs]; linarith
  have hC2Cs : C2 ≤ Cs := by rw [hCs]; linarith
  have hC10Cs : C10 ≤ Cs := by rw [hCs]; linarith
  have hCs0 : 0 ≤ Cs := hCcu.le.trans hCcCs
  have hCsCb : Cs ≤ Cb := by rw [hCb]; linarith
  have hCbpos : 0 < Cb := by rw [hCb]; linarith
  have hCcCb : Ccu ≤ Cb := hCcCs.trans hCsCb
  have hC1Cb : C1 ≤ Cb := hC1Cs.trans hCsCb
  have hC2Cb : C2 ≤ Cb := hC2Cs.trans hCsCb
  have hC10Cb : C10 ≤ Cb := hC10Cs.trans hCsCb
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℕ, Kb = max (max Kcu K1) (max K2 K10) := ⟨_, rfl⟩
  have hKcu : Kcu ≤ Kb := by rw [hKb]; simp [le_max_iff]
  have hK1 : K1 ≤ Kb := by rw [hKb]; simp [le_max_iff]
  have hK2 : K2 ≤ Kb := by rw [hKb]; simp [le_max_iff]
  have hK10 : K10 ≤ Kb := by rw [hKb]; simp [le_max_iff]
  refine ⟨B, Cb, hB, hCbpos, Kb, max (max (max Ncu N1) (max N2 N10)) (max N3 Ne), ?_⟩
  intro N f φ a b back late sh hN hVS
  have hNcu : Ncu ≤ N := by simp only [max_le_iff] at hN; omega
  have hN1' : N1 ≤ N := by simp only [max_le_iff] at hN; omega
  have hN2' : N2 ≤ N := by simp only [max_le_iff] at hN; omega
  have hN10 : N10 ≤ N := by simp only [max_le_iff] at hN; omega
  have hN3 : N3 ≤ N := by simp only [max_le_iff] at hN; omega
  have hNe' : Ne ≤ N := by simp only [max_le_iff] at hN; omega
  have hS := hVS.shell
  have hN2 : 2 ≤ N := hS.two_le
  have hN1 : 1 ≤ N := by omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0:ℝ) < N := by linarith
  have hL1 : 1 ≤ likelihoodScale δ N := by
    unfold likelihoodScale; exact Real.one_le_rpow hNr (by linarith)
  have hLS1 : 1 ≤ logScale N := outer_logScale_one_le hN2
  have hp : 0 ≤ likelihoodScale δ N := by linarith
  obtain ⟨hellLo, hell1, -⟩ := hNe N hNe' late sh hS.valid
  have hell0 : 0 < shellEll δ N late sh.r :=
    (Real.rpow_pos_of_pos hNpos _).trans_le hellLo
  have hD0 : 0 ≤ spacingD N := (spacingD_pos (by omega : 0 < N)).le
  have hm0 : 0 ≤ shellMass δ N late sh.r := shell_mass_nonneg δ N late sh.r
  have hU0 : 0 ≤ shellU δ N sh.r := by
    unfold shellU charge
    exact div_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) hS.valid.1.le) (sq_nonneg _)
  obtain ⟨-, -, -, hLEpos, hLEτ⟩ := lag_facts hδ hN1 late
  have hLE0 : 0 ≤ lagEnd δ N late := hLEpos.le
  have hτ0 : 0 ≤ avgTau δ N := hLE0.trans hLEτ
  have hR0 : 0 ≤ radiusR δ N := by unfold radiusR; positivity
  have hvis0 : ∀ z z' : Phase, 0 ≤ shellVisit δ N late sh.r ball' φ b z z' :=
    fun z z' => (hV2 N f φ b late sh hN3 hS z z').1
  -- Step A: the coefficient events
  obtain ⟨G₀cu, hG₀cu, S_cu, hcardcu, hGJcu⟩ :=
    hCU f hS.data φ hS.flow N hNcu hN2 a b hVS.ha hVS.hb hVS.hlen back
  choose GJ hGJ using hGJcu
  -- Step B, C, D: the visit, gram and repeated-source events
  obtain ⟨G1, hG1, hS1raw⟩ := hV1 N f φ b late sh hN1' hS
  obtain ⟨S1, hS1⟩ := choose_on_set hS1raw
  obtain ⟨G2, hG2c, hS2raw⟩ := hG2 N f φ b late sh hN2' hS
  obtain ⟨S2, hS2⟩ := choose_on_set hS2raw
  obtain ⟨G10, hG10, hrep10⟩ := hV10 N f φ b late sh hN10 hS a hVS.ha hVS.hb
    (le_trans hVS.hlen (stepLength_le_spacingD tuning ht N hN1)) back
  -- Step E: the intersection and the confidence shift
  have hC4 : (1+1+1+1 : ℝ) ≤ Real.exp (2 * likelihoodScale δ N) := by
    have := four_le_exp_two_mul hL1; linarith
  have hGc : SampleGood δ (a₀+3) (1+1+1+1) (productLaw f b N) (G₀cu ∩ G1 ∩ G2 ∩ G10) :=
    sampleGood_inter_same δ (a₀+3) (1+1+1) 1 _ _ G10 (by norm_num) zero_le_one hp
      (sampleGood_inter_same δ (a₀+3) (1+1) 1 _ _ G2 (by norm_num) zero_le_one hp
        (sampleGood_inter_same δ (a₀+3) 1 1 _ _ G1 zero_le_one zero_le_one hp hG₀cu hG1) hG2c) hG10
  have hG₀ : SampleGood δ (a₀+1) 1 (productLaw f b N) (G₀cu ∩ G1 ∩ G2 ∩ G10) := by
    have h := sampleGood_shift δ (a₀+3) (1+1+1+1) 2 _ _ hGc hC4
    have e : a₀ + 3 - 2 = a₀ + 1 := by ring
    rw [e] at h
    exact h
  have hGJ' : ∀ J, SampleGood δ (a₀+2) 1 (productLaw f b N) (GJ J) := fun J => by
    have h := sampleGood_shift δ (a₀+3) 1 1 _ _ (hGJ J).1 (one_le_exp_mul hL1)
    have e : a₀ + 3 - 1 = a₀ + 2 := by ring
    rw [e] at h
    exact h
  refine ⟨G₀cu ∩ G1 ∩ G2 ∩ G10, GJ, fun Z => S_cu Z ∩ S1 Z ∩ S2 Z, hG₀, hGJ', ?_⟩
  intro Z hZ
  obtain ⟨⟨⟨hZcu, hZ1⟩, hZ2⟩, hZ10⟩ := hZ
  obtain ⟨hcardA, hrowsA⟩ := hS1 Z hZ1
  obtain ⟨hcardB, hgramB⟩ := hS2 Z hZ2
  have hsA : S_cu Z ∩ S1 Z ∩ S2 Z ⊆ S1 Z := fun x hx => (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2
  have hsB : S_cu Z ∩ S1 Z ∩ S2 Z ⊆ S2 Z := fun x hx => (Finset.mem_inter.1 hx).2
  have hsC : S_cu Z ∩ S1 Z ∩ S2 Z ⊆ S_cu Z := fun x hx => (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).1
  have hrowS0 : ∀ i ∈ S_cu Z ∩ S1 Z ∩ S2 Z,
      (∑ j ∈ (S_cu Z ∩ S1 Z ∩ S2 Z).filter (fun j => j ≠ i), shellVisit δ N late sh.r ball' φ b (Z i) (Z j)) ≤
        C1*logScale N^K1*(1+shellMass δ N late sh.r) := by
    intro i hi
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter (fun j => j ≠ i) hsA) (fun j _ _ => hvis0 (Z i) (Z j))) ?_
    exact hrowsA i (hsA hi)
  have hbrX : 0 ≤ (spacingD N*(lagEnd δ N late)^2+radiusR δ N+avgTau δ N*spacingD N/radiusR δ N)+
      likelihoodScale δ N*(shellU δ N sh.r/shellEll δ N late sh.r*(1+shellMass δ N late sh.r)*
        (shellEll δ N late sh.r+B*(spacingD N)^2)) := by
    have hA : 0 ≤ spacingD N*(lagEnd δ N late)^2+radiusR δ N+avgTau δ N*spacingD N/radiusR δ N :=
      add_nonneg (add_nonneg (mul_nonneg hD0 (sq_nonneg _)) hR0)
        (div_nonneg (mul_nonneg hτ0 hD0) hR0)
    have hM : 0 ≤ shellU δ N sh.r/shellEll δ N late sh.r*(1+shellMass δ N late sh.r)*
        (shellEll δ N late sh.r+B*(spacingD N)^2) :=
      mul_nonneg (mul_nonneg (div_nonneg hU0 hell0.le) (by linarith))
        (add_nonneg hell0.le (mul_nonneg hB.le (sq_nonneg _)))
    exact add_nonneg hA (mul_nonneg hp hM)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- card
    have hc3 := card_inter3_le (S_cu Z) (S1 Z) (S2 Z)
    have hcR : ((N - (S_cu Z ∩ S1 Z ∩ S2 Z).card : ℕ) : ℝ) ≤
        ((N - (S_cu Z).card : ℕ) : ℝ) + ((N - (S1 Z).card : ℕ) : ℝ) + ((N - (S2 Z).card : ℕ) : ℝ) := by
      exact_mod_cast hc3
    have h1 := (hcardcu Z hZcu).trans (scale_le (logScale N) Ccu Cs (likelihoodScale δ N) Kcu Kb hLS1
      hCcu.le hCcCs hKcu hp)
    have h2 := hcardA.trans (scale_le (logScale N) C1 Cs (likelihoodScale δ N) K1 Kb hLS1 hC1.le hC1Cs hK1 hp)
    have h3 := hcardB.trans (scale_le (logScale N) C2 Cs (likelihoodScale δ N) K2 Kb hLS1 hC2.le hC2Cs hK2 hp)
    have e : Cb * logScale N ^ Kb * likelihoodScale δ N =
        Cs * logScale N ^ Kb * likelihoodScale δ N + Cs * logScale N ^ Kb * likelihoodScale δ N +
          Cs * logScale N ^ Kb * likelihoodScale δ N := by rw [hCb]; ring
    rw [e]
    linarith
  · -- rows
    intro i hi
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter (fun j => j ≠ i) hsA) (fun j _ _ => hvis0 (Z i) (Z j))) ?_
    have hm1 : 0 ≤ 1 + shellMass δ N late sh.r := by linarith
    exact (hrowsA i (hsA hi)).trans (scale_le (logScale N) C1 Cb (1 + shellMass δ N late sh.r) K1 Kb hLS1
      hC1.le hC1Cb hK1 hm1)
  · -- gram
    intro i hi
    have hX2 : 0 ≤ coreM δ N * (lagEnd δ N late)^3 + (lagEnd δ N late)^4 :=
      add_nonneg (mul_nonneg (by unfold coreM charge; positivity) (pow_nonneg hLE0 3)) (pow_nonneg hLE0 4)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsB
      (fun j _ _ => gradGram_nonneg (N := N) (markLaw f b) (shellGradient δ N late sh f φ b) (Z i) (Z j))) ?_
    exact (hgramB i (hsB hi)).trans (scale_le (logScale N) C2 Cb _ K2 Kb hLS1 hC2.le hC2Cb hK2 hX2)
  · -- coefficients
    intro J hZJ
    obtain ⟨hcoef1, hcoef2⟩ := (hGJ J).2 Z ⟨hZcu, hZJ⟩ (shellEll δ N late sh.r) hellLo hell1
    have hX : 0 ≤ shellEll δ N late sh.r + likelihoodScale δ N * (spacingD N)^2 :=
      add_nonneg hell0.le (mul_nonneg hp (sq_nonneg _))
    constructor
    · intro i hi
      exact (hcoef1 i (hsC hi)).trans (scale_le (logScale N) Ccu Cb _ Kcu Kb hLS1 hCcu.le
        hCcCb hKcu hX)
    · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsC (fun i _ _ => sq_nonneg _)) ?_
      exact hcoef2.trans (scale_le (logScale N) Ccu Cb (spacingD N) Kcu Kb hLS1 hCcu.le
        hCcCb hKcu hD0)
  · -- repeated sources
    exact (hrep10 Z hZ10 _ hrowS0).trans (scale_le (logScale N) C10 Cb _ K10 Kb hLS1 hC10.le
      hC10Cb hK10 hbrX)

end RepulsiveChaos.VariationAssembly
