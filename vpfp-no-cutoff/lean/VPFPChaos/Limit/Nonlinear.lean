module

public import VPFPChaos.Limit.Linear
public import VPFPChaos.Limit.Field

/-!
# Group D, part 3: the nonlinear equation (blueprint `LIMIT.md`, D4 and D5)

Field estimates for `fieldOf I h` (bound, Lipschitz dependence on `h` in the `B`-norm), the
Duhamel difference with two different fields, the contraction on a short time interval (D4) and
uniqueness by the weighted singular Gronwall inequality (D5).

Main declarations: `field_const`, `nonlinear_exists`, `nonlinear_unique_B`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- The density `(t, y) ↦ ρ_{h t}(y)` is jointly measurable. -/
theorem measurable_rhoOf_joint {h : ℝ → Phase → ℝ}
    (hh : Measurable fun p : ℝ × Phase => h p.1 p.2) :
    Measurable fun p : ℝ × Pos => rhoOf (h p.1) p.2 := by
  have hF : Measurable fun q : (ℝ × Pos) × Pos => h q.1.1 (q.1.2, q.2) :=
    hh.comp ((measurable_fst.fst).prodMk ((measurable_fst.snd).prodMk measurable_snd))
  exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))
    (f := fun q : (ℝ × Pos) × Pos => h q.1.1 (q.1.2, q.2))
    hF.stronglyMeasurable).measurable

/-- The density of a measurable phase-space function is measurable. -/
theorem measurable_rhoOf {f : Phase → ℝ} (hf : Measurable f) : Measurable (rhoOf f) :=
  (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))
    (f := fun q : Pos × Pos => f q) hf.stronglyMeasurable).measurable

/-- The field `(t, x) ↦ fieldOf I h t x` is jointly measurable. -/
theorem measurable_fieldOf_joint (I : Interaction) {h : ℝ → Phase → ℝ}
    (hh : Measurable fun p : ℝ × Phase => h p.1 p.2) :
    Measurable fun p : ℝ × Pos => fieldOf I h p.1 p.2 := by
  have hρ := measurable_rhoOf_joint hh
  have hK : Measurable fun q : (ℝ × Pos) × Pos => I.K (q.1.2 - q.2) :=
    (kernel_measurable I).comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hF : Measurable fun q : (ℝ × Pos) × Pos => rhoOf (h q.1.1) q.2 • I.K (q.1.2 - q.2) :=
    (hρ.comp ((measurable_fst.fst).prodMk measurable_snd)).smul hK
  exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict I.geom.cell)
    (f := fun q : (ℝ × Pos) × Pos => rhoOf (h q.1.1) q.2 • I.K (q.1.2 - q.2))
    hF.stronglyMeasurable).measurable

/-- The domain is `cell × Pos`, so the phase measure restricted to it is a product. -/
theorem restrict_domain_eq (G : Geometry) :
    (volume : Measure Phase).restrict G.domain
      = (volume.restrict G.cell).prod (volume : Measure Pos) := by
  rw [show G.domain = G.cell ×ˢ (Set.univ : Set Pos) from rfl,
    show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
    ← Measure.prod_restrict, Measure.restrict_univ]

/-- For `f` with finite `B`-norm, almost every fibre `v ↦ f (y, v)` over the cell is integrable. -/
theorem ae_fiber_integrable (G : Geometry) {f : Phase → ℝ} (hf : Measurable f)
    (hfin : normB G f < ⊤) :
    ∀ᵐ y ∂(volume.restrict G.cell), Integrable (fun v : Pos => f (y, v)) := by
  have hl : eLpNorm f 1 (volume.restrict G.domain) < ⊤ :=
    lt_of_le_of_lt (by unfold normB; exact le_self_add) hfin
  have hI : Integrable f (volume.restrict G.domain) :=
    memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 hl)
  rw [restrict_domain_eq G] at hI
  exact hI.prod_right_ae

/-- Fubini: the density of a difference is the difference of the densities, a.e. on the cell. -/
theorem rhoOf_sub_ae (G : Geometry) {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfin : normB G f < ⊤) (hgfin : normB G g < ⊤) :
    ∀ᵐ y ∂(volume.restrict G.cell), rhoOf (fun z => f z - g z) y = rhoOf f y - rhoOf g y := by
  filter_upwards [ae_fiber_integrable G hf hfin, ae_fiber_integrable G hg hgfin] with y h1 h2
  unfold rhoOf
  exact integral_sub h1 h2

/-- Finiteness of the two density norms from the `B`-norm bound. -/
theorem rho_fin_of (G : Geometry) {ρ : Pos → ℝ} {C : ℝ} {N : ℝ≥0∞}
    (hS : eLpNorm ρ 1 (volume.restrict G.cell) + eLpNorm ρ 256 (volume.restrict G.cell)
      ≤ ENNReal.ofReal C * N) (hN : N < ⊤) :
    eLpNorm ρ 1 (volume.restrict G.cell) < ⊤ ∧ eLpNorm ρ 256 (volume.restrict G.cell) < ⊤ := by
  have hT : ENNReal.ofReal C * N < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN
  have hsum := lt_of_le_of_lt hS hT
  exact ⟨lt_of_le_of_lt le_self_add hsum, lt_of_le_of_lt le_add_self hsum⟩

/-- Real bound from an `ℝ≥0∞` inequality with an `ofReal` product. -/
theorem toReal_le_of_mul_le {S N : ℝ≥0∞} {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hS : S ≤ ENNReal.ofReal C * N) (hN : N ≤ ENNReal.ofReal B) : S.toReal ≤ C * B := by
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC hB)
  calc S ≤ ENNReal.ofReal C * N := hS
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal B := mul_le_mul_of_nonneg_left hN zero_le
    _ = ENNReal.ofReal (C * B) := (ENNReal.ofReal_mul hC).symm

/-- **Field constants (N2).** There is `CN = CN(I)` with `‖E_h(t,x)‖ ≤ CN Bd` when `‖h_t‖_B ≤ Bd`,
and `‖E_h(t,x) - E_{h'}(t,x)‖ ≤ CN ‖h_t - h'_t‖_B` for all `x`. -/
theorem field_const (I : Interaction) : ∃ CN : ℝ, 0 ≤ CN ∧
    (∀ (h : ℝ → Phase → ℝ) (t Bd : ℝ), 0 ≤ Bd → Measurable (h t) →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, h t (z.1 + y, z.2) = h t z) →
      normB I.geom (h t) ≤ ENNReal.ofReal Bd → ∀ x : Pos, ‖fieldOf I h t x‖ ≤ CN * Bd) ∧
    (∀ (h h' : ℝ → Phase → ℝ) (t : ℝ), Measurable (h t) → Measurable (h' t) →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, h t (z.1 + y, z.2) = h t z) →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, h' t (z.1 + y, z.2) = h' t z) →
      normB I.geom (h t) < ⊤ → normB I.geom (h' t) < ⊤ → ∀ x : Pos,
      ‖fieldOf I h t x - fieldOf I h' t x‖
        ≤ CN * (normB I.geom (fun z => h t z - h' t z)).toReal) := by
  obtain ⟨Ck, hCk0, hk⟩ := kconv_bound I
  obtain ⟨Cr, hCr0, hr⟩ := rho_bounds I.geom
  refine ⟨Ck * Cr, mul_nonneg hCk0 hCr0, ?_, ?_⟩
  · intro h t Bd hBd hm hp hb x
    have hρ : Measurable (rhoOf (h t)) := measurable_rhoOf hm
    have hbfin : normB I.geom (h t) < ⊤ := lt_of_le_of_lt hb ENNReal.ofReal_lt_top
    obtain ⟨h1, h256⟩ := rho_fin_of I.geom (hr hm hp) hbfin
    have hS := (hr hm hp).trans (le_refl _)
    have hk1 := (hk (rhoOf (h t)) hρ h1 h256 x).2
    have hbound : eLpNorm (rhoOf (h t)) 1 (volume.restrict I.geom.cell)
        + eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell)
          ≤ ENNReal.ofReal Cr * ENNReal.ofReal Bd :=
      (hr hm hp).trans (mul_le_mul_of_nonneg_left hb zero_le)
    have hT := toReal_le_of_mul_le hCr0 hBd hbound le_rfl
    calc ‖fieldOf I h t x‖ = ‖kconv I (rhoOf (h t)) x‖ := rfl
      _ ≤ Ck * (eLpNorm (rhoOf (h t)) 1 (volume.restrict I.geom.cell)
            + eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell)).toReal := hk1
      _ ≤ Ck * (Cr * Bd) := mul_le_mul_of_nonneg_left hT hCk0
      _ = Ck * Cr * Bd := by ring
  · intro h h' t hm hm' hp hp' hfin hfin' x
    have hdm : Measurable (fun z => h t z - h' t z) := hm.sub hm'
    have hdp : ∀ y ∈ I.geom.periods, ∀ z : Phase,
        (fun z => h t z - h' t z) (z.1 + y, z.2) = (fun z => h t z - h' t z) z := by
      intro y hy z
      simp only [hp y hy z, hp' y hy z]
    have hdfin : normB I.geom (fun z => h t z - h' t z) < ⊤ :=
      lt_of_le_of_lt (normB_sub_le I.geom (h t) (h' t)) (ENNReal.add_lt_top.2 ⟨hfin, hfin'⟩)
    have hρ1 : Measurable (rhoOf (h t)) := measurable_rhoOf hm
    have hρ2 : Measurable (rhoOf (h' t)) := measurable_rhoOf hm'
    have hρd : Measurable (rhoOf (fun z => h t z - h' t z)) := measurable_rhoOf hdm
    obtain ⟨a1, a2⟩ := rho_fin_of I.geom (hr hm hp) hfin
    obtain ⟨b1, b2⟩ := rho_fin_of I.geom (hr hm' hp') hfin'
    obtain ⟨c1, c2⟩ := rho_fin_of I.geom (hr hdm hdp) hdfin
    have hk1 := hk (rhoOf (h t)) hρ1 a1 a2 x
    have hk2 := hk (rhoOf (h' t)) hρ2 b1 b2 x
    have hkd := (hk (rhoOf (fun z => h t z - h' t z)) hρd c1 c2 x).2
    have hae := rhoOf_sub_ae I.geom hm hm' hfin hfin'
    have hsplit : fieldOf I h t x - fieldOf I h' t x
        = kconv I (rhoOf (fun z => h t z - h' t z)) x := by
      show kconv I (rhoOf (h t)) x - kconv I (rhoOf (h' t)) x = _
      unfold kconv
      rw [← integral_sub hk1.1 hk2.1]
      refine integral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [hy, sub_smul]
    have hbd : eLpNorm (rhoOf (fun z => h t z - h' t z)) 1 (volume.restrict I.geom.cell)
        + eLpNorm (rhoOf (fun z => h t z - h' t z)) 256 (volume.restrict I.geom.cell)
          ≤ ENNReal.ofReal Cr * normB I.geom (fun z => h t z - h' t z) :=
      hr hdm hdp
    have hT := toReal_le_of_mul_le hCr0 ENNReal.toReal_nonneg hbd
      (ENNReal.ofReal_toReal hdfin.ne).ge
    rw [hsplit]
    calc ‖kconv I (rhoOf (fun z => h t z - h' t z)) x‖
        ≤ Ck * (eLpNorm (rhoOf (fun z => h t z - h' t z)) 1 (volume.restrict I.geom.cell)
            + eLpNorm (rhoOf (fun z => h t z - h' t z)) 256
              (volume.restrict I.geom.cell)).toReal := hkd
      _ ≤ Ck * (Cr * (normB I.geom (fun z => h t z - h' t z)).toReal) :=
          mul_le_mul_of_nonneg_left hT hCk0
      _ = Ck * Cr * (normB I.geom (fun z => h t z - h' t z)).toReal := by ring

/-- Triangle inequality for the `B`-norm of `Pos`-valued functions. -/
theorem normB_add_vec (G : Geometry) {f g : Phase → Pos} (hf : Measurable f) (hg : Measurable g) :
    normB G (fun z => f z + g z) ≤ normB G f + normB G g := by
  have hjb : Measurable (fun z : Phase => jb z.2 ^ 4) :=
    (measurable_jb.comp measurable_snd).pow_const 4
  unfold normB
  have e : (fun z : Phase => jb z.2 ^ 4 • (f z + g z))
      = fun z => jb z.2 ^ 4 • f z + jb z.2 ^ 4 • g z := by
    funext z
    rw [smul_add]
  rw [e]
  have h1 : eLpNorm (fun z => f z + g z) 1 (volume.restrict G.domain)
      ≤ eLpNorm f 1 (volume.restrict G.domain) + eLpNorm g 1 (volume.restrict G.domain) :=
    eLpNorm_add_le (le_refl (1 : ℝ≥0∞))
  have h2 : eLpNorm (fun z => jb z.2 ^ 4 • f z + jb z.2 ^ 4 • g z) 256 (volume.restrict G.domain)
      ≤ eLpNorm (fun z => jb z.2 ^ 4 • f z) 256 (volume.restrict G.domain)
        + eLpNorm (fun z => jb z.2 ^ 4 • g z) 256 (volume.restrict G.domain) :=
    eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 256)
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-- Triangle inequality for the `B`-norm of differences of `Pos`-valued functions. -/
theorem normB_sub_vec (G : Geometry) {f g : Phase → Pos} (hf : Measurable f) (hg : Measurable g) :
    normB G (fun z => f z - g z) ≤ normB G f + normB G g := by
  have hjb : Measurable (fun z : Phase => jb z.2 ^ 4) :=
    (measurable_jb.comp measurable_snd).pow_const 4
  unfold normB
  have e : (fun z : Phase => jb z.2 ^ 4 • (f z - g z))
      = fun z => jb z.2 ^ 4 • f z - jb z.2 ^ 4 • g z := by
    funext z
    rw [smul_sub]
  rw [e]
  have h1 : eLpNorm (fun z => f z - g z) 1 (volume.restrict G.domain)
      ≤ eLpNorm f 1 (volume.restrict G.domain) + eLpNorm g 1 (volume.restrict G.domain) :=
    eLpNorm_sub_le (le_refl (1 : ℝ≥0∞))
  have h2 : eLpNorm (fun z => jb z.2 ^ 4 • f z - jb z.2 ^ 4 • g z) 256 (volume.restrict G.domain)
      ≤ eLpNorm (fun z => jb z.2 ^ 4 • f z) 256 (volume.restrict G.domain)
        + eLpNorm (fun z => jb z.2 ^ 4 • g z) 256 (volume.restrict G.domain) :=
    eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 256)
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-- **Product estimate (N2 + Lipschitz).** For the `B`-valued vector fields `h_i E_i`:
`‖h_1 E_1 - h_2 E_2‖_B ≤ C_N (B_1 + B_2) ‖h_1 - h_2‖_B`. -/
theorem prod_normB_le (G : Geometry) {h1 h2 : Phase → ℝ} (hm1 : Measurable h1)
    (hm2 : Measurable h2) {E1 E2 : Pos → Pos} (hE1 : Measurable E1) (hE2 : Measurable E2)
    {CN Bd1 Bd2 : ℝ} (hCN : 0 ≤ CN) (hBd1 : 0 ≤ Bd1) (hBd2 : 0 ≤ Bd2)
    (hn2 : normB G h2 ≤ ENNReal.ofReal Bd2)
    (hE1b : ∀ x, ‖E1 x‖ ≤ CN * Bd1)
    (hEd : ∀ x, ‖E1 x - E2 x‖ ≤ CN * (normB G (fun z => h1 z - h2 z)).toReal)
    (hfin : normB G (fun z => h1 z - h2 z) < ⊤) :
    normB G (fun w => h1 w • E1 w.1 - h2 w • E2 w.1)
      ≤ ENNReal.ofReal (CN * (Bd1 + Bd2)) * normB G (fun z => h1 z - h2 z) := by
  set N := normB G (fun z => h1 z - h2 z) with hN
  set δ := N.toReal with hδ
  have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg
  have hNδ : N = ENNReal.ofReal δ := (ENNReal.ofReal_toReal hfin.ne).symm
  have hdm : Measurable (fun z => h1 z - h2 z) := hm1.sub hm2
  have hE1' : Measurable fun w : Phase => E1 w.1 := hE1.comp measurable_fst
  have hE2' : Measurable fun w : Phase => E2 w.1 := hE2.comp measurable_fst
  have e : (fun w : Phase => h1 w • E1 w.1 - h2 w • E2 w.1)
      = fun w => (h1 w - h2 w) • E1 w.1 + h2 w • (E1 w.1 - E2 w.1) := by
    funext w
    rw [sub_smul, smul_sub]
    abel
  have hA := normB_smul_le G hdm hE1' (mul_nonneg hCN hBd1) (fun z => hE1b z.1)
  have hB := normB_smul_le G hm2 (hE1'.sub hE2') (mul_nonneg hCN hδ0) (fun z => hEd z.1)
  have hB' : normB G (fun w => h2 w • (E1 w.1 - E2 w.1)) ≤ ENNReal.ofReal (CN * Bd2) * N := by
    refine hB.trans ?_
    calc ENNReal.ofReal (CN * δ) * normB G h2 ≤ ENNReal.ofReal (CN * δ) * ENNReal.ofReal Bd2 :=
          mul_le_mul_of_nonneg_left hn2 zero_le
      _ = ENNReal.ofReal (CN * δ * Bd2) := (ENNReal.ofReal_mul (mul_nonneg hCN hδ0)).symm
      _ = ENNReal.ofReal (CN * Bd2) * ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hCN hBd2)]
          congr 1
          ring
      _ = ENNReal.ofReal (CN * Bd2) * N := by rw [← hNδ]
  rw [e]
  refine (normB_add_vec G ((hm1.sub hm2).smul hE1') (hm2.smul (hE1'.sub hE2'))).trans ?_
  refine (add_le_add hA hB').trans (le_of_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hCN hBd1) (mul_nonneg hCN hBd2)]
  have hsum : CN * Bd1 + CN * Bd2 = CN * (Bd1 + Bd2) := by ring
  rw [hsum]

/-- **Difference identity for two fields.** For `t ∈ [0,T]` and a.e. `z`,
`duhamel(E₁,h₁)_t - duhamel(E₂,h₂)_t = -∫_0^t S_{t-s} ∇·(h₁E₁ - h₂E₂)_s ds`. -/
theorem duhamel_diff_ae (G : Geometry) (σ : ℝ) (hσ : 0 < σ) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1)
    {fIn : Phase → ℝ} {E1 E2 : ℝ → Pos → Pos}
    (hE1 : Measurable fun p : ℝ × Pos => E1 p.1 p.2) (hE2 : Measurable fun p : ℝ × Pos => E2 p.1 p.2)
    (hE1per : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E1 t (x + y) = E1 t x)
    (hE2per : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E2 t (x + y) = E2 t x)
    {M1 M2 : ℝ} (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hEM1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E1 t x‖ ≤ M1)
    (hEM2 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E2 t x‖ ≤ M2)
    {h1 h2 : ℝ → Phase → ℝ}
    (hh1 : Measurable fun p : ℝ × Phase => h1 p.1 p.2) (hh2 : Measurable fun p : ℝ × Phase => h2 p.1 p.2)
    (hper1 : ∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h1 t (z.1 + y, z.2) = h1 t z)
    (hper2 : ∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h2 t (z.1 + y, z.2) = h2 t z)
    (hbd1 : ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (h1 t) ≤ K)
    (hbd2 : ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (h2 t) ≤ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∀ᵐ z ∂(volume.restrict G.domain),
      duhamel σ fIn E1 h1 t z - duhamel σ fIn E2 h2 t z
        = -∫ s in (0 : ℝ)..t, SdivV σ (t - s)
            (fun w => h1 s w • E1 s w.1 - h2 s w • E2 s w.1) z := by
  obtain ⟨C, -, hCest⟩ := duhamel_estimate G σ hσ
  have hT1 : T ≤ 1 := hT.2
  have ht0 : 0 ≤ t := ht.1
  have hE1' := measurable_field_fst hE1
  have hE2' := measurable_field_fst hE2
  have hFm1 : Measurable fun p : ℝ × Phase => h1 p.1 p.2 • E1 p.1 p.2.1 := hh1.smul hE1'
  have hFm2 : Measurable fun p : ℝ × Phase => h2 p.1 p.2 • E2 p.1 p.2.1 := hh2.smul hE2'
  have hFm : Measurable fun p : ℝ × Phase => h1 p.1 p.2 • E1 p.1 p.2.1 - h2 p.1 p.2 • E2 p.1 p.2.1 :=
    hFm1.sub hFm2
  -- bounds of the single products on `[0,T]`
  have hAb1 : ∃ K : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T, normB G (fun w => h1 s w • E1 s w.1) ≤ K := by
    obtain ⟨K1, hK1⟩ := hbd1
    refine ⟨Real.toNNReal M1 * K1, fun s hs => ?_⟩
    calc normB G (fun w => h1 s w • E1 s w.1) ≤ ENNReal.ofReal M1 * normB G (h1 s) :=
          normB_smul_le G (measurable_slice_of hh1 s)
            (measurable_slice_of (f := fun p : ℝ × Phase => E1 p.1 p.2.1) hE1' s) hM1
            (fun z => hEM1 s hs z.1)
      _ ≤ ENNReal.ofReal M1 * K1 := mul_le_mul_of_nonneg_left (hK1 s hs) zero_le
      _ = ((Real.toNNReal M1 * K1 : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_mul]
          rfl
  have hAb2 : ∃ K : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T, normB G (fun w => h2 s w • E2 s w.1) ≤ K := by
    obtain ⟨K2, hK2⟩ := hbd2
    refine ⟨Real.toNNReal M2 * K2, fun s hs => ?_⟩
    calc normB G (fun w => h2 s w • E2 s w.1) ≤ ENNReal.ofReal M2 * normB G (h2 s) :=
          normB_smul_le G (measurable_slice_of hh2 s)
            (measurable_slice_of (f := fun p : ℝ × Phase => E2 p.1 p.2.1) hE2' s) hM2
            (fun z => hEM2 s hs z.1)
      _ ≤ ENNReal.ofReal M2 * K2 := mul_le_mul_of_nonneg_left (hK2 s hs) zero_le
      _ = ((Real.toNNReal M2 * K2 : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_mul]
          rfl
  obtain ⟨K1, hK1⟩ := hAb1
  obtain ⟨K2, hK2⟩ := hAb2
  have hpA1 : ∀ s, ∀ y ∈ G.periods, ∀ z : Phase,
      (fun w : Phase => h1 s w • E1 s w.1) (z.1 + y, z.2)
        = (fun w : Phase => h1 s w • E1 s w.1) z :=
    fun s y hy z => field_periodic G hE1per hper1 s y hy z
  have hpA2 : ∀ s, ∀ y ∈ G.periods, ∀ z : Phase,
      (fun w : Phase => h2 s w • E2 s w.1) (z.1 + y, z.2)
        = (fun w : Phase => h2 s w • E2 s w.1) z :=
    fun s y hy z => field_periodic G hE2per hper2 s y hy z
  have hI1 := (hCest T hT (fun s w => h1 s w • E1 s w.1)
    (by simpa using hFm1) (fun t y hy z => hpA1 t y hy z) ⟨K1, hK1⟩ t ht).1
  have hI2 := (hCest T hT (fun s w => h2 s w • E2 s w.1)
    (by simpa using hFm2) (fun t y hy z => hpA2 t y hy z) ⟨K2, hK2⟩ t ht).1
  -- pointwise identity in `z` for each `s`
  have hpt : ∀ s ∈ Ioc (0 : ℝ) t, ∀ᵐ z ∂(volume.restrict G.domain),
      SdivV σ (t - s) (fun w => h1 s w • E1 s w.1 - h2 s w • E2 s w.1) z
        = SdivV σ (t - s) (fun w => h1 s w • E1 s w.1) z
          - SdivV σ (t - s) (fun w => h2 s w • E2 s w.1) z := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with hst | hlt
    · refine ae_of_all _ (fun z => ?_)
      simp [hst, SdivV_zero_time]
    · have hτ : t - s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.1, ht.2, hT1]⟩
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, by linarith [hs.2, ht.2]⟩
      have hm1 : Measurable (fun w : Phase => h1 s w • E1 s w.1) :=
        measurable_slice_of (f := fun p : ℝ × Phase => h1 p.1 p.2 • E1 p.1 p.2.1) hFm1 s
      have hm2 : Measurable (fun w : Phase => h2 s w • E2 s w.1) :=
        measurable_slice_of (f := fun p : ℝ × Phase => h2 p.1 p.2 • E2 p.1 p.2.1) hFm2 s
      have hf1 : ∫⁻ z in G.domain, ‖(fun w : Phase => h1 s w • E1 s w.1) z‖ₑ < ⊤ :=
        lintegral_lt_top_of_normB_vec G hm1 (lt_of_le_of_lt (hK1 s hsT) ENNReal.coe_lt_top)
      have hf2 : ∫⁻ z in G.domain, ‖(fun w : Phase => h2 s w • E2 s w.1) z‖ₑ < ⊤ :=
        lintegral_lt_top_of_normB_vec G hm2 (lt_of_le_of_lt (hK2 s hsT) ENNReal.coe_lt_top)
      exact SdivV_sub_ae G σ hσ hτ hm1 hm2 (fun y hy z => hpA1 s y hy z)
        (fun y hy z => hpA2 s y hy z) hf1 hf2
  -- the a.e. swap in `(s,z)`
  have hms : MeasurableSet {x : ℝ × Phase |
      SdivV σ (t - x.1) (fun w => h1 x.1 w • E1 x.1 w.1 - h2 x.1 w • E2 x.1 w.1) x.2
        = SdivV σ (t - x.1) (fun w => h1 x.1 w • E1 x.1 w.1) x.2
          - SdivV σ (t - x.1) (fun w => h2 x.1 w • E2 x.1 w.1) x.2} := by
    apply measurableSet_eq_fun
    · exact measurable_SdivV_t σ t (F := fun s w => h1 s w • E1 s w.1 - h2 s w • E2 s w.1) hFm
    · exact (measurable_SdivV_t σ t (F := fun s w => h1 s w • E1 s w.1) hFm1).sub
        (measurable_SdivV_t σ t (F := fun s w => h2 s w • E2 s w.1) hFm2)
  have hswap := ae_swap_Ioc_phase (P := fun s z =>
      SdivV σ (t - s) (fun w => h1 s w • E1 s w.1 - h2 s w • E2 s w.1) z
        = SdivV σ (t - s) (fun w => h1 s w • E1 s w.1) z
          - SdivV σ (t - s) (fun w => h2 s w • E2 s w.1) z) G t hms hpt
  filter_upwards [hI1, hI2, hswap] with z hz1 hz2 hz3
  have hsplit : ∫ s in (0 : ℝ)..t, SdivV σ (t - s)
        (fun w => h1 s w • E1 s w.1 - h2 s w • E2 s w.1) z
      = (∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => h1 s w • E1 s w.1) z)
        - ∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => h2 s w • E2 s w.1) z := by
    rw [← intervalIntegral.integral_sub hz1 hz2, intervalIntegral.integral_of_le ht0,
      intervalIntegral.integral_of_le ht0]
    exact MeasureTheory.integral_congr_ae (by filter_upwards [hz3] with s hs; exact hs)
  unfold duhamel
  rw [hsplit]
  ring

/-- The kernel integral `∫_0^t (t-s)^{-1/2} ds = 2√t`. -/
theorem kernel_int_eq {t : ℝ} (ht0 : 0 ≤ t) :
    ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)))
      = ENNReal.ofReal (2 * Real.sqrt t) := by
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hc := hi.comp_sub_left t
  have hc' : IntervalIntegrable (fun x : ℝ => (t - x) ^ (-(1 / 2 : ℝ))) volume 0 t := by
    simp only [sub_zero, sub_self] at hc
    exact hc.symm
  have hfi : IntegrableOn (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).1 hc'
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) t)] fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Real.rpow_nonneg (by linarith [hs.2]) _
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn]
  congr 1
  rw [← intervalIntegral.integral_of_le ht0,
    intervalIntegral.integral_comp_sub_left (f := fun y : ℝ => y ^ (-(1 / 2 : ℝ))) t,
    sub_self, sub_zero, integral_rpow (Or.inl (by norm_num)),
    show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.sqrt_eq_rpow]
  ring

/-- Bound of a single product `h_s E_s` on a slice where `‖E_s‖ ≤ M`. -/
theorem prod_slice_normB_le (G : Geometry) {h : ℝ → Phase → ℝ}
    (hh : Measurable fun p : ℝ × Phase => h p.1 p.2) {E : ℝ → Pos → Pos}
    (hE : Measurable fun p : ℝ × Pos => E p.1 p.2) {M : ℝ} (hM : 0 ≤ M) {s : ℝ}
    (hEs : ∀ x, ‖E s x‖ ≤ M) :
    normB G (fun w => h s w • E s w.1) ≤ ENNReal.ofReal M * normB G (h s) :=
  normB_smul_le G (measurable_slice_of hh s)
    (measurable_slice_of (f := fun p : ℝ × Phase => E p.1 p.2.1) (measurable_field_fst hE) s)
    hM (fun z => hEs z.1)

/-- **Duhamel difference bound.** With the constant of `duhamel_estimate`:
`‖duh(E₁,h₁)_t - duh(E₂,h₂)_t‖_B ≤ C ∫_0^t (t-s)^{-1/2} ‖h_1E_1 - h_2E_2‖_B(s) ds`. -/
theorem duhamel_diff_bound (G : Geometry) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ Ioc (0 : ℝ) 1, ∀ (fIn : Phase → ℝ) (E1 E2 : ℝ → Pos → Pos),
      Measurable (fun p : ℝ × Pos => E1 p.1 p.2) → Measurable (fun p : ℝ × Pos => E2 p.1 p.2) →
      (∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E1 t (x + y) = E1 t x) →
      (∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E2 t (x + y) = E2 t x) →
      ∀ M1 M2 : ℝ, 0 ≤ M1 → 0 ≤ M2 →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E1 t x‖ ≤ M1) → (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E2 t x‖ ≤ M2) →
      ∀ h1 h2 : ℝ → Phase → ℝ,
      Measurable (fun p : ℝ × Phase => h1 p.1 p.2) → Measurable (fun p : ℝ × Phase => h2 p.1 p.2) →
      (∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h1 t (z.1 + y, z.2) = h1 t z) →
      (∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h2 t (z.1 + y, z.2) = h2 t z) →
      (∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (h1 t) ≤ K) →
      (∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (h2 t) ≤ K) →
      ∀ t ∈ Icc (0 : ℝ) T,
        normB G (fun z => duhamel σ fIn E1 h1 t z - duhamel σ fIn E2 h2 t z)
          ≤ ENNReal.ofReal C * ∫⁻ s in Set.Ioc 0 t,
              ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)))
                * normB G (fun w => h1 s w • E1 s w.1 - h2 s w • E2 s w.1) := by
  obtain ⟨C, hC0, hCest⟩ := duhamel_estimate G σ hσ
  refine ⟨C, hC0, fun T hT fIn E1 E2 hE1 hE2 hE1per hE2per M1 M2 hM1 hM2 hEM1 hEM2
    h1 h2 hh1 hh2 hper1 hper2 hbd1 hbd2 t ht => ?_⟩
  have hae := duhamel_diff_ae G σ hσ hT (fIn := fIn) hE1 hE2 hE1per hE2per hM1 hM2 hEM1 hEM2 hh1 hh2
    hper1 hper2 hbd1 hbd2 ht
  have hFm : Measurable fun p : ℝ × Phase => h1 p.1 p.2 • E1 p.1 p.2.1 - h2 p.1 p.2 • E2 p.1 p.2.1 :=
    (hh1.smul (measurable_field_fst hE1)).sub (hh2.smul (measurable_field_fst hE2))
  obtain ⟨K1, hK1⟩ := hbd1
  obtain ⟨K2, hK2⟩ := hbd2
  have hFb : ∃ K : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T,
      normB G (fun w => h1 s w • E1 s w.1 - h2 s w • E2 s w.1) ≤ K := by
    refine ⟨Real.toNNReal M1 * K1 + Real.toNNReal M2 * K2, fun s hs => ?_⟩
    have hs1 : Measurable fun w : Phase => h1 s w • E1 s w.1 :=
      (measurable_slice_of hh1 s).smul
        (measurable_slice_of (f := fun p : ℝ × Phase => E1 p.1 p.2.1) (measurable_field_fst hE1) s)
    have hs2 : Measurable fun w : Phase => h2 s w • E2 s w.1 :=
      (measurable_slice_of hh2 s).smul
        (measurable_slice_of (f := fun p : ℝ × Phase => E2 p.1 p.2.1) (measurable_field_fst hE2) s)
    calc normB G (fun w => h1 s w • E1 s w.1 - h2 s w • E2 s w.1)
        ≤ normB G (fun w => h1 s w • E1 s w.1) + normB G (fun w => h2 s w • E2 s w.1) :=
          normB_sub_vec G hs1 hs2
      _ ≤ ENNReal.ofReal M1 * normB G (h1 s) + ENNReal.ofReal M2 * normB G (h2 s) :=
          add_le_add (prod_slice_normB_le G hh1 hE1 hM1 (fun x => hEM1 s hs x))
            (prod_slice_normB_le G hh2 hE2 hM2 (fun x => hEM2 s hs x))
      _ ≤ ENNReal.ofReal M1 * K1 + ENNReal.ofReal M2 * K2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hK1 s hs) zero_le)
            (mul_le_mul_of_nonneg_left (hK2 s hs) zero_le)
      _ = ((Real.toNNReal M1 * K1 + Real.toNNReal M2 * K2 : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
          rfl
  have hper : ∀ t, ∀ y ∈ G.periods, ∀ z : Phase,
      (fun w : Phase => h1 t w • E1 t w.1 - h2 t w • E2 t w.1) (z.1 + y, z.2)
        = (fun w : Phase => h1 t w • E1 t w.1 - h2 t w • E2 t w.1) z := by
    intro t y hy z
    show h1 t (z.1 + y, z.2) • E1 t (z.1 + y) - h2 t (z.1 + y, z.2) • E2 t (z.1 + y)
      = h1 t z • E1 t z.1 - h2 t z • E2 t z.1
    rw [field_periodic G hE1per hper1 t y hy z, field_periodic G hE2per hper2 t y hy z]
  have hE := (hCest T hT (fun s w => h1 s w • E1 s w.1 - h2 s w • E2 s w.1) hFm hper hFb t ht).2
  have e1 : normB G (fun z => duhamel σ fIn E1 h1 t z - duhamel σ fIn E2 h2 t z)
      = normB G (fun z => -∫ s in (0 : ℝ)..t, SdivV σ (t - s)
          (fun w => h1 s w • E1 s w.1 - h2 s w • E2 s w.1) z) :=
    normB_congr_ae G (by filter_upwards [hae] with z hz; exact hz)
  rw [e1, normB_neg_eq]
  exact hE

/-- The free solution is bounded on `[0,T]` by a constant times `‖f_in‖_B` (`C` independent of `t`). -/
theorem Sfree_bound_Icc (G : Geometry) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, ∀ (fIn : Phase → ℝ),
      Measurable fIn → (∀ y ∈ G.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z) →
      normB G (Sfree σ t fIn) ≤ ENNReal.ofReal C * normB G fIn := by
  obtain ⟨Cs, hCs0, hCs⟩ := Sfree_normB_le G σ hσ
  refine ⟨max Cs 1, le_trans zero_le_one (le_max_right _ _), fun T hT t ht fIn hf hper => ?_⟩
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · have hS : Sfree σ t fIn = fIn := by
      rw [← h0]
      unfold Sfree
      simp
    rw [hS]
    refine le_mul_of_one_le_left zero_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · exact (hCs t ⟨hpos, ht.2.trans hT.2⟩ fIn hf hper).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le)

/-- A quantity bounded by `a + D (1/2)^j` for every `j` is bounded by `a`. -/
theorem le_of_geom_le {x a : ℝ≥0∞} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ j : ℕ, x ≤ a + ENNReal.ofReal (D * (1 / 2) ^ j)) : x ≤ a := by
  have ht : Tendsto (fun j : ℕ => D * (1 / 2 : ℝ) ^ j) atTop (𝓝 (D * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul D
  have ht' : Tendsto (fun j : ℕ => a + ENNReal.ofReal (D * (1 / 2 : ℝ) ^ j)) atTop
      (𝓝 (a + ENNReal.ofReal (D * 0))) :=
    tendsto_const_nhds.add (ENNReal.tendsto_ofReal ht)
  have hle := ge_of_tendsto ht' (Eventually.of_forall h)
  simpa using hle

/-- The Picard iterates of the nonlinear equation: `H 0 = S_t f_in` and `H (j+1) = Φ(H j)`
with `Φ(h) = duhamel σ f_in (E_h) h`, `E_h = fieldOf I h`. -/
noncomputable def nonlinPicard (I : Interaction) (fIn : Phase → ℝ) : ℕ → ℝ → Phase → ℝ
  | 0 => fun t z => Sfree I.σ t fIn z
  | j + 1 => fun t z => duhamel I.σ fIn (fieldOf I (nonlinPicard I fIn j)) (nonlinPicard I fIn j) t z

/-- The Picard iterates are jointly measurable. -/
theorem nonlinPicard_measurable (I : Interaction) {fIn : Phase → ℝ} (hf : Measurable fIn) (j : ℕ) :
    Measurable fun p : ℝ × Phase => nonlinPicard I fIn j p.1 p.2 := by
  induction j with
  | zero => exact measurable_Sfree I.σ hf
  | succ j ih => exact duhamel_measurable I.σ hf (measurable_fieldOf_joint I ih) ih

/-- The Picard iterates are periodic in the phase variable. -/
theorem nonlinPicard_periodic (I : Interaction) {fIn : Phase → ℝ}
    (hf : ∀ y ∈ I.geom.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z) (j : ℕ) :
    ∀ t, ∀ y ∈ I.geom.periods, ∀ z : Phase,
      nonlinPicard I fIn j t (z.1 + y, z.2) = nonlinPicard I fIn j t z := by
  induction j with
  | zero => exact fun t y hy z => Sfree_periodic I.geom I.σ t hf y hy z
  | succ j ih =>
    exact fun t => duhamel_periodic I.geom I.σ hf
      (E := fieldOf I (nonlinPicard I fIn j)) (fun t y hy x => fieldOf_periodic I _ t y hy x) ih t

/-- Slices of a jointly measurable function along the `Pos` variable. -/
theorem measurable_slice_pos {X : Type*} [MeasurableSpace X] {f : ℝ × Pos → X} (hf : Measurable f)
    (s : ℝ) : Measurable (fun x : Pos => f (s, x)) :=
  Measurable.comp (g := f) (f := fun x : Pos => ((s, x) : ℝ × Pos)) hf
    (measurable_const.prodMk measurable_id)

/-- Pull a kernel bound through the Duhamel integral. -/
theorem lint_kernel_mul {t q : ℝ} {c : ℝ≥0∞} {g : ℝ → ℝ≥0∞} (hc : c ≠ ⊤)
    (hq : ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) ≤ ENNReal.ofReal q)
    (hg : ∀ s ∈ Set.Ioc (0 : ℝ) t, g s ≤ c) :
    ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * g s
      ≤ ENNReal.ofReal q * c := by
  calc ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * g s
      ≤ ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * c :=
        setLIntegral_mono' measurableSet_Ioc
          (fun s hs => mul_le_mul_of_nonneg_left (hg s hs) zero_le)
    _ = (∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)))) * c :=
        lintegral_mul_const' _ _ hc
    _ ≤ ENNReal.ofReal q * c := mul_le_mul_of_nonneg_right hq zero_le

/-- Products of nonnegative reals as `ENNReal.ofReal`. -/
theorem ofReal_mul4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal (a * (b * (c * d)))
      = ENNReal.ofReal a * (ENNReal.ofReal b * (ENNReal.ofReal c * ENNReal.ofReal d)) := by
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb, ENNReal.ofReal_mul hc]

/-- **Nonlinear existence on a short time (D4).** The ball of radius `R = 2 C_S B0 + 1` in
`C([0,T0],B)` is invariant under the Duhamel map with field `E_h = fieldOf I h`, which is a
`1/2`-contraction there; the fixed point is the limit of the Picard iterates. `T0` and `Bd`
depend only on `I` and `B0`. -/
theorem nonlinear_exists (I : Interaction) (B0 : ℝ) (hB0 : 0 ≤ B0) :
    ∃ T0 : ℝ, T0 ∈ Ioc (0 : ℝ) 1 ∧ ∃ Bd : ℝ, ∀ fIn : Phase → ℝ, Measurable fIn →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z) →
      normB I.geom fIn ≤ ENNReal.ofReal B0 →
      ∃ h : ℝ → Phase → ℝ, BSolution I.geom T0 h Bd ∧
        ∀ t ∈ Icc (0 : ℝ) T0, ∀ᵐ z ∂(volume.restrict I.geom.domain),
          h t z = duhamel I.σ fIn (fieldOf I h) h t z := by
  obtain ⟨CN, hCN0, hfb, hfl⟩ := field_const I
  obtain ⟨CS, hCS0, hSb⟩ := Sfree_bound_Icc I.geom I.σ I.σ_pos
  obtain ⟨CD, hCD0, hDb⟩ := duhamel_diff_bound I.geom I.σ I.σ_pos
  obtain ⟨CE, hCE0, hEb⟩ := duhamel_estimate I.geom I.σ I.σ_pos
  obtain ⟨K0, hK0def⟩ : ∃ K0 : ℝ, K0 = CS * B0 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K0 := by rw [hK0def]; exact mul_nonneg hCS0 hB0
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 2 * K0 + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hRdef]; linarith
  have hKR : K0 ≤ R / 2 := by rw [hRdef]; linarith
  have hX : 0 ≤ CN * R := mul_nonneg hCN0 hR0.le
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 8 * (CD + CE) * (CN * R) + 1 := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by
    rw [hκdef]
    nlinarith [mul_nonneg (add_nonneg hCD0 hCE0) hX]
  have hκpos : 0 < κ := by linarith
  obtain ⟨T0, hT0def⟩ : ∃ T0 : ℝ, T0 = (1 / κ) ^ 2 := ⟨_, rfl⟩
  have hs : Real.sqrt T0 = 1 / κ := by
    rw [hT0def]
    exact Real.sqrt_sq (one_div_pos.2 hκpos).le
  have hT0 : T0 ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [hT0def]
      exact pow_pos (one_div_pos.2 hκpos) 2
    · rw [hT0def]
      exact pow_le_one₀ (one_div_pos.2 hκpos).le ((div_le_one hκpos).2 (by linarith))
  have hq0 : 0 ≤ 2 / κ := div_nonneg zero_le_two hκpos.le
  -- smallness of the kernel constants
  have hsm1 : CE * (CN * R) * (2 / κ) ≤ 1 / 2 := by
    have e : CE * (CN * R) * (2 / κ) = (2 * (CE * (CN * R))) / κ := by ring
    rw [e, div_le_iff₀ hκpos, hκdef]
    nlinarith [mul_nonneg (add_nonneg hCD0 hCE0) hX, mul_nonneg hCE0 hX, mul_nonneg hCD0 hX]
  have hsm2 : CD * (CN * (R + R)) * (2 / κ) ≤ 1 / 2 := by
    have e : CD * (CN * (R + R)) * (2 / κ) = (4 * (CD * (CN * R))) / κ := by ring
    rw [e, div_le_iff₀ hκpos, hκdef]
    nlinarith [mul_nonneg hCE0 hX, mul_nonneg hCD0 hX]
  refine ⟨T0, hT0, R, fun fIn hf hper hB => ?_⟩
  -- kernel bound on `[0,T0]`
  have hkern : ∀ t ∈ Icc (0 : ℝ) T0,
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) ≤ ENNReal.ofReal (2 / κ) := by
    intro t ht
    rw [kernel_int_eq ht.1]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.sqrt t ≤ Real.sqrt T0 := Real.sqrt_le_sqrt ht.2
    rw [hs] at h1
    calc 2 * Real.sqrt t ≤ 2 * (1 / κ) := by linarith
      _ = 2 / κ := by ring
  have hmeasS : ∀ j : ℕ, Measurable (fun p : ℝ × Phase => nonlinPicard I fIn j p.1 p.2) :=
    fun j => nonlinPicard_measurable I hf j
  have hsl : ∀ (j : ℕ) (t : ℝ), Measurable (nonlinPicard I fIn j t) :=
    fun j t => measurable_slice_of (nonlinPicard_measurable I hf j) t
  have hperH : ∀ (j : ℕ) (t : ℝ), ∀ y ∈ I.geom.periods, ∀ z : Phase,
      nonlinPicard I fIn j t (z.1 + y, z.2) = nonlinPicard I fIn j t z :=
    fun j => fun t => nonlinPicard_periodic I hper j t
  have hfsl : ∀ (j : ℕ) (t : ℝ), Measurable (fieldOf I (nonlinPicard I fIn j) t) :=
    fun j t => measurable_slice_pos (measurable_fieldOf_joint I (hmeasS j)) t
  have hfper : ∀ (j : ℕ) (t : ℝ), ∀ y ∈ I.geom.periods, ∀ x : Pos,
      fieldOf I (nonlinPicard I fIn j) t (x + y) = fieldOf I (nonlinPicard I fIn j) t x :=
    fun j t => fieldOf_periodic I (nonlinPicard I fIn j) t
  -- the initial datum
  have hH0 : ∀ t ∈ Icc (0 : ℝ) T0, normB I.geom (nonlinPicard I fIn 0 t) ≤ ENNReal.ofReal K0 := by
    intro t ht
    show normB I.geom (Sfree I.σ t fIn) ≤ _
    refine (hSb T0 hT0 t ht fIn hf hper).trans ?_
    rw [hK0def, ENNReal.ofReal_mul hCS0]
    exact mul_le_mul_of_nonneg_left hB zero_le
  -- uniform ball bound for the iterates
  have hQ : ∀ j : ℕ, ∀ t ∈ Icc (0 : ℝ) T0,
      normB I.geom (nonlinPicard I fIn j t) ≤ ENNReal.ofReal R := by
    intro j
    induction j with
    | zero =>
      intro t ht
      refine (hH0 t ht).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith
    | succ j ih =>
      intro t ht
      have hsplit : normB I.geom (nonlinPicard I fIn (j + 1) t)
          ≤ normB I.geom (Sfree I.σ t fIn) + normB I.geom
              (fun z => duhamel I.σ fIn (fieldOf I (nonlinPicard I fIn j)) (nonlinPicard I fIn j) t z
                - Sfree I.σ t fIn z) := by
        have e : nonlinPicard I fIn (j + 1) t = fun z => Sfree I.σ t fIn z
            + (duhamel I.σ fIn (fieldOf I (nonlinPicard I fIn j)) (nonlinPicard I fIn j) t z
              - Sfree I.σ t fIn z) := by
          funext z
          simp only [nonlinPicard]
          ring
        rw [e]
        exact normB_add_le' I.geom _ _
      have hFm : Measurable fun p : ℝ × Phase =>
          nonlinPicard I fIn j p.1 p.2 • fieldOf I (nonlinPicard I fIn j) p.1 p.2.1 :=
        (nonlinPicard_measurable I hf j).smul
          (measurable_field_fst (measurable_fieldOf_joint I (hmeasS j)))
      have hFper : ∀ s, ∀ y ∈ I.geom.periods, ∀ z : Phase,
          (fun w : Phase => nonlinPicard I fIn j s w • fieldOf I (nonlinPicard I fIn j) s w.1)
              (z.1 + y, z.2)
            = (fun w : Phase => nonlinPicard I fIn j s w • fieldOf I (nonlinPicard I fIn j) s w.1) z :=
        fun s y hy z => field_periodic I.geom (fun t => fieldOf_periodic I _ t) (hperH j) s y hy z
      have hFbd : ∀ s ∈ Icc (0 : ℝ) T0, normB I.geom
          (fun w : Phase => nonlinPicard I fIn j s w • fieldOf I (nonlinPicard I fIn j) s w.1)
            ≤ ENNReal.ofReal (CN * R) * ENNReal.ofReal R := by
        intro s hs
        have hfw : Measurable fun w : Phase => fieldOf I (nonlinPicard I fIn j) s w.1 :=
          (hfsl j s).comp measurable_fst
        refine (normB_smul_le I.geom (hsl j s) hfw (mul_nonneg hCN0 hR0.le)
            (fun z => hfb (nonlinPicard I fIn j) s R hR0.le (hsl j s) (hperH j s) (ih s hs) z.1)).trans ?_
        exact mul_le_mul_of_nonneg_left (ih s hs) zero_le
      have hK : ∃ K : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T0, normB I.geom
          (fun w : Phase => nonlinPicard I fIn j s w • fieldOf I (nonlinPicard I fIn j) s w.1) ≤ K :=
        ⟨Real.toNNReal (CN * R) * Real.toNNReal R, fun s hs =>
          (hFbd s hs).trans (le_of_eq (by rw [ENNReal.coe_mul]; rfl))⟩
      have hneg : (fun z => duhamel I.σ fIn (fieldOf I (nonlinPicard I fIn j)) (nonlinPicard I fIn j) t z
            - Sfree I.σ t fIn z)
          = fun z => -∫ s in (0 : ℝ)..t, SdivV I.σ (t - s)
              (fun w => nonlinPicard I fIn j s w • fieldOf I (nonlinPicard I fIn j) s w.1) z := by
        funext z
        unfold duhamel
        ring
      have hbd1 : normB I.geom
          (fun z => duhamel I.σ fIn (fieldOf I (nonlinPicard I fIn j)) (nonlinPicard I fIn j) t z
            - Sfree I.σ t fIn z)
          ≤ ENNReal.ofReal CE * (ENNReal.ofReal (2 / κ)
              * (ENNReal.ofReal (CN * R) * ENNReal.ofReal R)) := by
        rw [hneg, normB_neg_eq]
        refine (hEb T0 hT0 _ hFm hFper hK t ht).2.trans ?_
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        exact lint_kernel_mul (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          (hkern t ht) (fun s hs => hFbd s ⟨hs.1.le, hs.2.trans ht.2⟩)
      have hfinal : ENNReal.ofReal K0 + ENNReal.ofReal CE * (ENNReal.ofReal (2 / κ)
          * (ENNReal.ofReal (CN * R) * ENNReal.ofReal R)) ≤ ENNReal.ofReal R := by
        have hpos : 0 ≤ CE * ((2 / κ) * ((CN * R) * R)) :=
          mul_nonneg hCE0 (mul_nonneg hq0 (mul_nonneg hX hR0.le))
        rw [← ofReal_mul4 hCE0 hq0 hX, ← ENNReal.ofReal_add hK0 hpos]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_right hsm1 hR0.le]
      calc normB I.geom (nonlinPicard I fIn (j + 1) t)
          ≤ normB I.geom (Sfree I.σ t fIn) + normB I.geom
              (fun z => duhamel I.σ fIn (fieldOf I (nonlinPicard I fIn j)) (nonlinPicard I fIn j) t z
                - Sfree I.σ t fIn z) := hsplit
        _ ≤ ENNReal.ofReal K0 + ENNReal.ofReal CE * (ENNReal.ofReal (2 / κ)
              * (ENNReal.ofReal (CN * R) * ENNReal.ofReal R)) := add_le_add (hH0 t ht) hbd1
        _ ≤ ENNReal.ofReal R := hfinal
  have hsucc : ∀ (j : ℕ) (t : ℝ) (z : Phase), nonlinPicard I fIn (j + 1) t z
      = duhamel I.σ fIn (fieldOf I (nonlinPicard I fIn j)) (nonlinPicard I fIn j) t z :=
    fun _ _ _ => rfl
  have hcnn : 0 ≤ CN * (R + R) := mul_nonneg hCN0 (by linarith)
  -- contraction step for a Duhamel difference
  have hcontr : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T0 → ∀ (g : ℝ → ENNReal) (Y : ℝ), 0 ≤ Y →
      (∀ s ∈ Set.Ioc (0 : ℝ) t, g s ≤ ENNReal.ofReal (CN * (R + R)) * ENNReal.ofReal Y) →
      ENNReal.ofReal CD * ∫⁻ s in Set.Ioc (0 : ℝ) t,
        ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * g s ≤ ENNReal.ofReal (1 / 2 * Y) := by
    intro t ht g Y hY hg
    have hc : ENNReal.ofReal (CN * (R + R)) * ENNReal.ofReal Y ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hI := lint_kernel_mul hc (hkern t ht) hg
    calc ENNReal.ofReal CD * ∫⁻ s in Set.Ioc (0 : ℝ) t,
          ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * g s
        ≤ ENNReal.ofReal CD * (ENNReal.ofReal (2 / κ)
            * (ENNReal.ofReal (CN * (R + R)) * ENNReal.ofReal Y)) :=
          mul_le_mul_of_nonneg_left hI zero_le
      _ = ENNReal.ofReal (CD * (2 / κ * (CN * (R + R) * Y))) :=
          (ofReal_mul4 (c := CN * (R + R)) (d := Y) hCD0 hq0 hcnn).symm
      _ ≤ ENNReal.ofReal (1 / 2 * Y) := ENNReal.ofReal_le_ofReal (by
          calc CD * (2 / κ * (CN * (R + R) * Y)) = (CD * (CN * (R + R)) * (2 / κ)) * Y := by ring
            _ ≤ 1 / 2 * Y := mul_le_mul_of_nonneg_right hsm2 hY)
  -- increments of the iterates
  have hD : ∀ j : ℕ, ∀ t ∈ Icc (0 : ℝ) T0,
      normB I.geom (fun z => nonlinPicard I fIn (j + 1) t z - nonlinPicard I fIn j t z)
        ≤ ENNReal.ofReal (2 * R * (1 / 2) ^ j) := by
    intro j
    induction j with
    | zero =>
      intro t ht
      refine (normB_sub_le I.geom _ _).trans ?_
      refine (add_le_add (hQ 1 t ht) (hQ 0 t ht)).trans (le_of_eq ?_)
      rw [pow_zero, mul_one, ← ENNReal.ofReal_add hR0.le hR0.le]
      congr 1
      ring
    | succ j ih =>
      intro t ht
      have hEM : ∀ j' : ℕ, ∀ s ∈ Icc (0 : ℝ) T0, ∀ x,
          ‖fieldOf I (nonlinPicard I fIn j') s x‖ ≤ CN * R :=
        fun j' s hs x => hfb (nonlinPicard I fIn j') s R hR0.le (hsl j' s) (hperH j' s) (hQ j' s hs) x
      have hbdK : ∀ j' : ℕ, ∃ K : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T0,
          normB I.geom (nonlinPicard I fIn j' s) ≤ K :=
        fun j' => ⟨Real.toNNReal R, fun s hs => hQ j' s hs⟩
      have hdiff := hDb T0 hT0 fIn (fieldOf I (nonlinPicard I fIn (j + 1)))
        (fieldOf I (nonlinPicard I fIn j)) (measurable_fieldOf_joint I (hmeasS (j + 1)))
        (measurable_fieldOf_joint I (hmeasS j)) (fun t => fieldOf_periodic I _ t)
        (fun t => fieldOf_periodic I _ t) (CN * R) (CN * R) (mul_nonneg hCN0 hR0.le)
        (mul_nonneg hCN0 hR0.le) (hEM (j + 1)) (hEM j) (nonlinPicard I fIn (j + 1))
        (nonlinPicard I fIn j) (hmeasS (j + 1)) (hmeasS j) (hperH (j + 1)) (hperH j)
        (hbdK (j + 1)) (hbdK j) t ht
      have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) t,
          normB I.geom (fun w => nonlinPicard I fIn (j + 1) s w
              • fieldOf I (nonlinPicard I fIn (j + 1)) s w.1
            - nonlinPicard I fIn j s w • fieldOf I (nonlinPicard I fIn j) s w.1)
            ≤ ENNReal.ofReal (CN * (R + R)) * ENNReal.ofReal (2 * R * (1 / 2) ^ j) := by
        intro s hs
        have hsI : s ∈ Icc (0 : ℝ) T0 := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hfin : normB I.geom (fun z => nonlinPicard I fIn (j + 1) s z - nonlinPicard I fIn j s z)
            < ⊤ :=
          lt_of_le_of_lt (normB_sub_le I.geom _ _)
            (ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (hQ (j + 1) s hsI) ENNReal.ofReal_lt_top,
              lt_of_le_of_lt (hQ j s hsI) ENNReal.ofReal_lt_top⟩)
        have hP := prod_normB_le I.geom (hsl (j + 1) s) (hsl j s) (hfsl (j + 1) s) (hfsl j s)
          (CN := CN) (Bd1 := R) (Bd2 := R) hCN0 hR0.le hR0.le (hQ j s hsI) (hEM (j + 1) s hsI)
          (fun x => hfl (nonlinPicard I fIn (j + 1)) (nonlinPicard I fIn j) s (hsl (j + 1) s)
            (hsl j s) (hperH (j + 1) s) (hperH j s)
            (lt_of_le_of_lt (hQ (j + 1) s hsI) ENNReal.ofReal_lt_top)
            (lt_of_le_of_lt (hQ j s hsI) ENNReal.ofReal_lt_top) x) hfin
        exact hP.trans (mul_le_mul_of_nonneg_left (ih s hsI) zero_le)
      have hY0 : 0 ≤ 2 * R * (1 / 2) ^ j := mul_nonneg (by linarith) (by positivity)
      have hgoal : (fun z => nonlinPicard I fIn (j + 1 + 1) t z - nonlinPicard I fIn (j + 1) t z)
          = fun z => duhamel I.σ fIn (fieldOf I (nonlinPicard I fIn (j + 1))) (nonlinPicard I fIn (j + 1)) t z
            - duhamel I.σ fIn (fieldOf I (nonlinPicard I fIn j)) (nonlinPicard I fIn j) t z := by
        funext z
        rw [hsucc (j + 1) t z, hsucc j t z]
      rw [hgoal]
      refine hdiff.trans ((hcontr t ht _ _ hY0 hpt).trans (le_of_eq ?_))
      congr 1
      ring
  have hEMall : ∀ j' : ℕ, ∀ s ∈ Icc (0 : ℝ) T0, ∀ x,
      ‖fieldOf I (nonlinPicard I fIn j') s x‖ ≤ CN * R :=
    fun j' s hs x => hfb (nonlinPicard I fIn j') s R hR0.le (hsl j' s) (hperH j' s) (hQ j' s hs) x
  have hbdKall : ∀ j' : ℕ, ∃ K : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T0,
      normB I.geom (nonlinPicard I fIn j' s) ≤ K :=
    fun j' => ⟨Real.toNNReal R, fun s hs => hQ j' s hs⟩
  have hD0 : 0 ≤ 4 * (2 * R) := by linarith
  -- the limit of the iterates
  obtain ⟨h, hbs, hgeo⟩ := geom_limit I.geom T0 (H := nonlinPicard I fIn) hmeasS hperH
    (K := 2 * R) (K0 := K0) (by linarith) hK0 hH0 hD
  have hball : ∀ t ∈ Icc (0 : ℝ) T0, normB I.geom (h t) ≤ ENNReal.ofReal R := by
    intro t ht
    refine le_of_geom_le (D := 4 * (2 * R)) hD0 (fun j => ?_)
    have e : (fun z => (h t z - nonlinPicard I fIn j t z) + nonlinPicard I fIn j t z) = h t := by
      funext z
      ring
    rw [← e]
    refine (normB_add_le' I.geom _ _).trans ?_
    rw [add_comm]
    exact add_le_add (hQ j t ht) (hgeo j t ht)
  have hsol : BSolution I.geom T0 h R := ⟨hbs.meas, hbs.periodic, fun t ht => hball t ht⟩
  have hsH : ∀ s ∈ Icc (0 : ℝ) T0, ∀ x, ‖fieldOf I h s x‖ ≤ CN * R :=
    fun s hs x => hfb h s R hR0.le (measurable_slice_of hsol.meas s) (hsol.periodic s) (hball s hs) x
  have hfh : ∀ s : ℝ, Measurable (fieldOf I h s) :=
    fun s => measurable_slice_pos (measurable_fieldOf_joint I hsol.meas) s
  -- the fixed-point identity, via the geometric tail
  have hfix : ∀ t ∈ Icc (0 : ℝ) T0, ∀ j : ℕ,
      normB I.geom (fun z => h t z - duhamel I.σ fIn (fieldOf I h) h t z)
        ≤ ENNReal.ofReal (4 * (2 * R) * (1 / 2) ^ j) := by
    intro t ht j
    have hdecomp : (fun z => h t z - duhamel I.σ fIn (fieldOf I h) h t z)
        = fun z => (h t z - nonlinPicard I fIn (j + 1) t z)
          + (duhamel I.σ fIn (fieldOf I (nonlinPicard I fIn j)) (nonlinPicard I fIn j) t z
            - duhamel I.σ fIn (fieldOf I h) h t z) := by
      funext z
      rw [hsucc j t z]
      ring
    have hY0 : 0 ≤ 4 * (2 * R) * (1 / 2) ^ j := mul_nonneg hD0 (by positivity)
    have hg : ∀ s ∈ Set.Ioc (0 : ℝ) t,
        normB I.geom (fun w => nonlinPicard I fIn j s w • fieldOf I (nonlinPicard I fIn j) s w.1
          - h s w • fieldOf I h s w.1)
          ≤ ENNReal.ofReal (CN * (R + R)) * ENNReal.ofReal (4 * (2 * R) * (1 / 2) ^ j) := by
      intro s hs
      have hsI : s ∈ Icc (0 : ℝ) T0 := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hfin : normB I.geom (fun z => nonlinPicard I fIn j s z - h s z) < ⊤ :=
        lt_of_le_of_lt (normB_sub_le I.geom _ _)
          (ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (hQ j s hsI) ENNReal.ofReal_lt_top,
            lt_of_le_of_lt (hball s hsI) ENNReal.ofReal_lt_top⟩)
      have hdiffs : normB I.geom (fun z => nonlinPicard I fIn j s z - h s z)
          ≤ ENNReal.ofReal (4 * (2 * R) * (1 / 2) ^ j) := by
        rw [normB_sub_comm]
        exact hgeo j s hsI
      have hP := prod_normB_le I.geom (hsl j s) (measurable_slice_of hsol.meas s) (hfsl j s) (hfh s)
        (CN := CN) (Bd1 := R) (Bd2 := R) hCN0 hR0.le hR0.le (hball s hsI) (hEMall j s hsI)
        (fun x => hfl (nonlinPicard I fIn j) h s (hsl j s) (measurable_slice_of hsol.meas s)
          (hperH j s) (hsol.periodic s)
          (lt_of_le_of_lt (hQ j s hsI) ENNReal.ofReal_lt_top)
          (lt_of_le_of_lt (hball s hsI) ENNReal.ofReal_lt_top) x) hfin
      exact hP.trans (mul_le_mul_of_nonneg_left hdiffs zero_le)
    have hx : normB I.geom (fun z => duhamel I.σ fIn (fieldOf I (nonlinPicard I fIn j))
          (nonlinPicard I fIn j) t z - duhamel I.σ fIn (fieldOf I h) h t z)
        ≤ ENNReal.ofReal (1 / 2 * (4 * (2 * R) * (1 / 2) ^ j)) :=
      (hDb T0 hT0 fIn (fieldOf I (nonlinPicard I fIn j)) (fieldOf I h)
        (measurable_fieldOf_joint I (hmeasS j)) (measurable_fieldOf_joint I hsol.meas)
        (fun t => fieldOf_periodic I _ t) (fun t => fieldOf_periodic I _ t) (CN * R) (CN * R)
        (mul_nonneg hCN0 hR0.le) (mul_nonneg hCN0 hR0.le) (hEMall j) hsH
        (nonlinPicard I fIn j) h (hmeasS j) hsol.meas (hperH j) hsol.periodic (hbdKall j)
        ⟨Real.toNNReal R, fun s hs => hball s hs⟩ t ht).trans (hcontr t ht _ _ hY0 hg)
    have hpa : 0 ≤ 4 * (2 * R) * (1 / 2) ^ (j + 1) := mul_nonneg hD0 (by positivity)
    have hpb : 0 ≤ 1 / 2 * (4 * (2 * R) * (1 / 2) ^ j) := mul_nonneg (by norm_num) hY0
    calc normB I.geom (fun z => h t z - duhamel I.σ fIn (fieldOf I h) h t z)
        = normB I.geom (fun z => (h t z - nonlinPicard I fIn (j + 1) t z)
          + (duhamel I.σ fIn (fieldOf I (nonlinPicard I fIn j)) (nonlinPicard I fIn j) t z
            - duhamel I.σ fIn (fieldOf I h) h t z)) := by rw [hdecomp]
      _ ≤ normB I.geom (fun z => h t z - nonlinPicard I fIn (j + 1) t z)
          + normB I.geom (fun z => duhamel I.σ fIn (fieldOf I (nonlinPicard I fIn j))
            (nonlinPicard I fIn j) t z - duhamel I.σ fIn (fieldOf I h) h t z) :=
          normB_add_le' I.geom _ _
      _ ≤ ENNReal.ofReal (4 * (2 * R) * (1 / 2) ^ (j + 1))
          + ENNReal.ofReal (1 / 2 * (4 * (2 * R) * (1 / 2) ^ j)) :=
          add_le_add (hgeo (j + 1) t ht) hx
      _ = ENNReal.ofReal (4 * (2 * R) * (1 / 2) ^ j) := by
          rw [← ENNReal.ofReal_add hpa hpb]
          congr 1
          ring
  have hfixed : ∀ t ∈ Icc (0 : ℝ) T0, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ fIn (fieldOf I h) h t z := fun t ht =>
    ae_eq_of_normB_eq_zero I.geom (zero_of_geom_le hD0 (hfix t ht))
  exact ⟨h, hsol, hfixed⟩

/-- **Uniqueness of the nonlinear solution in the `B` class (D5).** Two solutions with the same
datum and the self-consistent field coincide: the weighted Gronwall lemma with `A = 0` applies to
the difference of the `B`-norms, by the product estimate and the Duhamel difference bound. -/
theorem nonlinear_unique_B (I : Interaction) (T : ℝ) (hT : T ∈ Ioc (0 : ℝ) 1)
    (fIn : Phase → ℝ) (hf : Measurable fIn)
    (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    (hfin : normB I.geom fIn < ⊤) {Bd Bd' : ℝ} {h h' : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd) (hh' : BSolution I.geom T h' Bd')
    (e : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ fIn (fieldOf I h) h t z)
    (e' : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h' t z = duhamel I.σ fIn (fieldOf I h') h' t z) :
    ∀ t ∈ Icc (0 : ℝ) T, h' t =ᵐ[volume.restrict I.geom.domain] h t := by
  obtain ⟨CN, hCN0, hfb, hfl⟩ := field_const I
  obtain ⟨CD, hCD0, hDb⟩ := duhamel_diff_bound I.geom I.σ I.σ_pos
  set M' : ℝ := max Bd' 0 with hM'
  set M : ℝ := max Bd 0 with hM
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hM0 : 0 ≤ M := le_max_right _ _
  have hb' : ∀ s ∈ Icc (0 : ℝ) T, normB I.geom (h' s) ≤ ENNReal.ofReal M' :=
    fun s hs => (hh'.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hb : ∀ s ∈ Icc (0 : ℝ) T, normB I.geom (h s) ≤ ENNReal.ofReal M :=
    fun s hs => (hh.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hEB' : ∀ s ∈ Icc (0 : ℝ) T, ∀ x, ‖fieldOf I h' s x‖ ≤ CN * M' :=
    fun s hs x => hfb h' s M' hM'0 (measurable_slice_of hh'.meas s) (hh'.periodic s) (hb' s hs) x
  have hEB : ∀ s ∈ Icc (0 : ℝ) T, ∀ x, ‖fieldOf I h s x‖ ≤ CN * M :=
    fun s hs x => hfb h s M hM0 (measurable_slice_of hh.meas s) (hh.periodic s) (hb s hs) x
  have hfin' : ∀ s ∈ Icc (0 : ℝ) T, normB I.geom (fun z => h' s z - h s z) < ⊤ := fun s hs =>
    lt_of_le_of_lt (normB_sub_le I.geom _ _)
      (ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (hb' s hs) ENNReal.ofReal_lt_top,
        lt_of_le_of_lt (hb s hs) ENNReal.ofReal_lt_top⟩)
  -- pointwise product estimate
  have hpt : ∀ s ∈ Icc (0 : ℝ) T,
      normB I.geom (fun w => h' s w • fieldOf I h' s w.1 - h s w • fieldOf I h s w.1)
        ≤ ENNReal.ofReal (CN * (M' + M)) * normB I.geom (fun z => h' s z - h s z) := by
    intro s hs
    exact prod_normB_le I.geom (measurable_slice_of hh'.meas s) (measurable_slice_of hh.meas s)
      (measurable_slice_pos (measurable_fieldOf_joint I hh'.meas) s)
      (measurable_slice_pos (measurable_fieldOf_joint I hh.meas) s)
      (CN := CN) (Bd1 := M') (Bd2 := M) hCN0 hM'0 hM0 (hb s hs) (hEB' s hs)
      (fun x => hfl h' h s (measurable_slice_of hh'.meas s) (measurable_slice_of hh.meas s)
        (hh'.periodic s) (hh.periodic s)
        (lt_of_le_of_lt (hb' s hs) ENNReal.ofReal_lt_top)
        (lt_of_le_of_lt (hb s hs) ENNReal.ofReal_lt_top) x) (hfin' s hs)
  have hmeasu : Measurable (fun s => normB I.geom (fun z => h' s z - h s z)) :=
    measurable_normB_time I.geom (h := fun t z => h' t z - h t z) (hh'.meas.sub hh.meas)
  have hK : ∃ K : NNReal, ∀ s ∈ Icc (0 : ℝ) T,
      normB I.geom (fun z => h' s z - h s z) ≤ K :=
    ⟨Real.toNNReal (M' + M), fun s hs => (normB_sub_le I.geom _ _).trans
      ((add_le_add (hb' s hs) (hb s hs)).trans (le_of_eq (ENNReal.ofReal_add hM'0 hM0).symm))⟩
  obtain ⟨Cg, hCg⟩ := weighted_gronwall (Real.toNNReal (CD * (CN * (M' + M))))
  intro t ht
  have hstep : ∀ s ∈ Icc (0 : ℝ) T, normB I.geom (fun z => h' s z - h s z)
      ≤ 0 + ENNReal.ofReal (CD * (CN * (M' + M))) * ∫⁻ r in Set.Ioc 0 s,
        ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * normB I.geom (fun z => h' r z - h r z) := by
    intro s hs
    have hfg : (fun z => h' s z - h s z) =ᵐ[volume.restrict I.geom.domain]
        (fun z => duhamel I.σ fIn (fieldOf I h') h' s z - duhamel I.σ fIn (fieldOf I h) h s z) := by
      filter_upwards [e' s hs, e s hs] with z h1 h2
      rw [h1, h2]
    rw [zero_add, normB_congr_ae I.geom hfg]
    refine (hDb T hT fIn (fieldOf I h') (fieldOf I h) (measurable_fieldOf_joint I hh'.meas)
      (measurable_fieldOf_joint I hh.meas) (fun t => fieldOf_periodic I _ t)
      (fun t => fieldOf_periodic I _ t) (CN * M') (CN * M) (mul_nonneg hCN0 hM'0)
      (mul_nonneg hCN0 hM0) hEB' hEB h' h hh'.meas hh.meas hh'.periodic hh.periodic
      ⟨Real.toNNReal M', fun r hr => hb' r hr⟩ ⟨Real.toNNReal M, fun r hr => hb r hr⟩ s hs).trans ?_
    have hint : ∫⁻ r in Set.Ioc 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ)))
        * normB I.geom (fun w => h' r w • fieldOf I h' r w.1 - h r w • fieldOf I h r w.1)
        ≤ ENNReal.ofReal (CN * (M' + M)) * ∫⁻ r in Set.Ioc 0 s,
          ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * normB I.geom (fun z => h' r z - h r z) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioc (fun r hr => ?_)
      exact (mul_le_mul_of_nonneg_left (hpt r ⟨hr.1.le, hr.2.trans hs.2⟩) zero_le).trans
        (le_of_eq (mul_left_comm _ _ _))
    calc ENNReal.ofReal CD * ∫⁻ r in Set.Ioc 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ)))
          * normB I.geom (fun w => h' r w • fieldOf I h' r w.1 - h r w • fieldOf I h r w.1)
        ≤ ENNReal.ofReal CD * (ENNReal.ofReal (CN * (M' + M)) * ∫⁻ r in Set.Ioc 0 s,
          ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * normB I.geom (fun z => h' r z - h r z)) :=
          mul_le_mul_of_nonneg_left hint zero_le
      _ = ENNReal.ofReal (CD * (CN * (M' + M))) * ∫⁻ r in Set.Ioc 0 s,
          ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * normB I.geom (fun z => h' r z - h r z) := by
          rw [ENNReal.ofReal_mul hCD0, mul_assoc]
  have h0 := hCg T hT (fun s => normB I.geom (fun z => h' s z - h s z)) 0 hmeasu hK hstep t ht
  have hz : normB I.geom (fun z => h' t z - h t z) = 0 :=
    le_antisymm (h0.trans_eq (mul_zero _)) zero_le
  exact ae_eq_of_normB_eq_zero I.geom hz

end VPFPChaos
