module

public import ChaosF.Section3.Proofs.CpPreA
public import ChaosF.Section3.Proofs.CpLim
public import ChaosF.Section3.WorkUnif
public import ChaosF.Section3.Proofs.CpTime
public import ChaosF.Section3.Proofs.CpPreC
public import ChaosF.Section3.Proofs.CpPreD
public import ChaosF.Section3.Proofs.CpPreE

/-! # Part F, Section 3: the signed estimate for the test function `cp_g` (FILE CpPreB, prefix `cp_`)

`cp_BalStmt` is the statement of `cp_balance` (the balance of the Coulomb work on the slabs,
proved in CpBalA, CpBalB1, CpBalB); it is an explicit hypothesis here.  `cp_pre` combines it with
`Work.SignedUnif` (the bound of the signed velocity work) and with the pointwise facts of
CpPreA, CpPreC, CpPreD: `cp_Cg` (box bound), `cp_p3` (Hessian transport), `cp_p4` (Hessian jumps),
`cp_p5` (pair term), `cp_p1` (integrability), and the abstract `cp_combine` (CpPreE).

Correction (this writer): in the earlier statement the jump sum over `M.image σ ∪ M.image σ'`
sat inside the time integral (`∫ u, (pairs u + Σ_τ …)`), giving a factor `t`; the jump bound
`cp_jump_pos` is a point bound `s⁴/(U w²)`, so the sum is now outside the integral, multiplied by
`s²/w²`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The statement of `cp_balance`, as a proposition. -/
def cp_BalStmt : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (t : ℝ) (P : Work.Pars) (U s w Vb Λ R L : ℝ) (M : Finset ℕ)
    (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos)
    (Xd Vd : ℕ → cp_Lat → ℝ → Pos) (J : Finset ℝ),
    0 ≤ t → Sparse.IsSystem ζ P.ε Finset.univ 0 t γ (fun _ _ => 0) → cp_Slabs P.ε U w M σ σ' a →
    (∀ m ∈ M, 0 ≤ σ m ∧ σ' m ≤ t) → (∀ x ∈ J, x ∈ Icc 0 t) → (∀ m ∈ M, σ m ∈ J ∧ σ' m ∈ J) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, ∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ t →
      Disjoint (Ioo a' b') (J : Set ℝ) → ContDiffOn ℝ 1 (X m e) (Icc a' b') ∧
        ContDiffOn ℝ 1 (V m e) (Icc a' b')) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousOn (X m e) (Icc 0 t) ∧ ContinuousOn (V m e) (Icc 0 t)) →
    (∀ u ∈ Ioo 0 t, u ∉ J → ∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e u) u ∧
      HasDerivAt (V m e) (Vd m e u) u ∧ ‖Vd m e u‖ ≤ Vb ∧ 16 * Λ * ‖Xd m e u - V m e u‖ ≤ U / 8) →
    (∀ u ∈ Icc 0 t, ∀ m ∈ M, ∀ e ∈ 𝒞 m, U / 4 ≤ ‖w • (mx_pt e).2 - V m e u‖ ∧ ‖X m e u‖ ≤ R) →
    (∀ u ∈ Icc 0 t, ∀ i ∈ A, ‖(γ u i).1‖ ≤ R) → 0 ≤ Vb → 1 ≤ Λ → 1 + Real.log (2 + 4 * R / P.ε) ≤ Λ →
    L ^ 2 * w ≤ U / 16 →
    ∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members A entry u, cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 ≤
      C * Λ * (M.card * A.card * s ^ 2 / U + s ^ 2 / (U * w) *
          (∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members A entry u, ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖)
        + (∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members A entry u,
            ∑ l ∈ (Sparse.members A entry u).erase i, ‖(γ u i).1 - (γ u l).1‖ *
              Sparse.pairF ζ P.ε (γ u) i l *
                (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w) +
                  s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2))))
        + C * |Work.Zv ζ P A entry γ t (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2)|
        + C * A.card * t * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) *
            Real.exp (-L ^ 2 / 4))

/-- The signed estimate for `cp_g` on the labels of a `Work.Data` configuration: the balance
(`cp_BalStmt`) with `|Zv|` bounded by `Work.SignedUnif`, the boxes by `cp_Cg`, the pairs by
`cp_p3` and `cp_p5`, the jumps by `cp_p4`. -/
theorem cp_pre (hS : Work.SignedUnif) (hB : cp_BalStmt)
    (Cz Δ C₀ δ' : ℝ) (hΔ : sigmaStar < Δ) (hC₀ : 0 < C₀) (hδ : sigmaStar / 2 < δ') (Dd : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ζ : ℝ → ℝ, Cutoff ζ → CutoffBound Cz ζ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ (P : Work.Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t : ℝ),
      Work.Data ζ P Δ C₀ Dd A entry γ t →
      ∀ (U w Vb Λ L : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
        (X V Xd Vd : ℕ → cp_Lat → ℝ → Pos) (J : Finset ℝ),
      w ≤ P.U → cp_Slabs P.ε U w M σ σ' a → (∀ m ∈ M, 0 ≤ σ m ∧ σ' m ≤ t) →
      (∀ x ∈ J, x ∈ Icc 0 t) → (∀ m ∈ M, σ m ∈ J ∧ σ' m ∈ J) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, ∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ t →
        Disjoint (Ioo a' b') (J : Set ℝ) → ContDiffOn ℝ 1 (X m e) (Icc a' b') ∧
          ContDiffOn ℝ 1 (V m e) (Icc a' b')) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, Continuous (X m e) ∧ Continuous (V m e)) →
      (∀ u ∈ Ioo 0 t, u ∉ J → ∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e u) u ∧
        HasDerivAt (V m e) (Vd m e u) u ∧ ‖Vd m e u‖ ≤ Vb ∧ 16 * Λ * ‖Xd m e u - V m e u‖ ≤ U / 8) →
      (∀ u ∈ Icc 0 t, ∀ m ∈ M, ∀ e ∈ 𝒞 m, U / 4 ≤ ‖w • (mx_pt e).2 - V m e u‖ ∧
        ‖X m e u‖ ≤ (N : ℝ) ^ (2 * Dd)) →
      (∀ u ∈ Icc 0 t, ∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖w • (mx_pt e).2 - V m e u‖ ≤ 8 * U) →
      (∀ u ∈ Icc 0 t, ∀ i ∈ A, ‖(γ u i).1‖ ≤ (N : ℝ) ^ (2 * Dd)) → 0 ≤ Vb → 1 ≤ Λ →
      1 + Real.log (2 + 4 * (N : ℝ) ^ (2 * Dd) / P.ε) ≤ Λ → L ^ 2 * w ≤ U / 16 →
      ∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members A entry u,
          cp_Qp P.ε (Work.s P N) w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 ≤
        C * Λ ^ 2 * (M.card * A.card * (Work.s P N) ^ 2 / U
          + (Work.s P N) ^ 2 / (U * w) * (∫ u in (0 : ℝ)..t,
              ∑ i ∈ Sparse.members A entry u, ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖)
          + (N : ℝ) ^ δ' * ((Work.s P N) ^ 2 / (U * w ^ 2)) * (1 + P.U / w) * Work.gain P N
          + ((Work.s P N) ^ 2 / w ^ 2) * (∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members A entry u,
              ∑ l ∈ (Sparse.members A entry u).erase i,
                Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) *
                  (cp_Qp P.ε (Work.s P N) w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2
                    + (Work.s P N) ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U
                      + Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε)))
          + ((Work.s P N) ^ 2 / w ^ 2) * ∑ τ ∈ M.image σ ∪ M.image σ', ∑ i ∈ Sparse.members A entry τ,
              ∑ l ∈ (Sparse.members A entry τ).erase i,
                Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) * ((Work.s P N) ^ 2 / U))
        + C * A.card * t * (Work.s P N) ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) *
            Real.exp (-L ^ 2 / 4)) := by
  obtain ⟨CS, hCS0, N₀, hSU⟩ := hS Cz Δ C₀ δ' hΔ hC₀ hδ Dd
  obtain ⟨CB, hCB0, hBal⟩ := hB
  obtain ⟨Ccg, hCcg0, hCcg⟩ := cp_pre_Cg
  obtain ⟨C3, hC30, hC3⟩ := cp_p3
  obtain ⟨C4, hC40, hC4⟩ := cp_p4
  obtain ⟨C5, hC50, hC5⟩ := cp_p5
  have hX0 : 0 ≤ 1 + C5 + Ccg + CS * (Ccg + C3 + C4) := by
    have := mul_nonneg hCS0.le (by linarith : (0:ℝ) ≤ Ccg + C3 + C4)
    linarith
  refine ⟨1 + CB * (1 + C5 + Ccg + CS * (Ccg + C3 + C4)), by nlinarith, N₀, ?_⟩
  intro ζ hζ hCz N hN hN2 P A entry γ t hD U w Vb Λ L M σ σ' a 𝒞 X V Xd Vd J hwP hSl hσ hJ hσJ
    hC1 hCont hder hbox1 hbox2 hγb hVb hΛ1 hΛ hLw
  have hε : 0 < P.ε := hD.pos.2.1
  have hP0 : 0 < P.U := hD.pos.1
  have hk1 : 1 ≤ P.k := hD.pos.2.2.1
  have ht0 : 0 ≤ t := hD.horizon.1
  obtain ⟨-, hw, hwU, hU⟩ := hSl.pos
  have hch : 0 ≤ charge N / P.ε := by unfold charge; positivity
  have hs2 : (Work.s P N) ^ 2 = charge N / P.ε := Real.sq_sqrt hch
  have hγc : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 t) ∧
      ContinuousOn (fun u => (γ u i).2) (Icc 0 t) := fun i =>
    ⟨fun τ hτ => (hD.system.position i (Finset.mem_univ i) τ hτ).continuousWithinAt,
      fun τ hτ => (hD.system.velocity i (Finset.mem_univ i) τ hτ).continuousWithinAt⟩
  have hContOn : ∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousOn (X m e) (Icc 0 t) ∧
      ContinuousOn (V m e) (Icc 0 t) := fun m hm e he =>
    ⟨(hCont m hm e he).1.continuousOn, (hCont m hm e he).2.continuousOn⟩
  set R : ℝ := (N : ℝ) ^ (2 * Dd) with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  set s : ℝ := Work.s P N with hsdef
  have hs0 : 0 ≤ s := by rw [hsdef]; exact Real.sqrt_nonneg _
  set Bc : ℝ := Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε with hBcdef
  have hBc0 : 0 ≤ Bc := by
    have h1 : 0 ≤ Vb / U ^ 2 := div_nonneg hVb (by positivity)
    have h2 : 0 ≤ Real.exp (-L ^ 2 / 8) / P.ε := div_nonneg (Real.exp_pos _).le hε.le
    rw [hBcdef]; linarith
  have hAAnn : ∀ u : ℝ, 0 ≤ ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹ :=
    fun u => Finset.sum_nonneg fun m hm => inv_nonneg.2 (hSl.slab m (Finset.mem_filter.1 hm).1).2.2.le
  have hmu0 : ∀ r : ℝ, 0 ≤ r → 0 ≤ Sparse.mu r := fun r hr => by
    unfold Sparse.mu; exact inv_nonneg.2 (by linarith)
  have hlog1 : 1 + Real.log (2 + 2 * R / P.ε) ≤ Λ := by
    have h4 : 2 * R / P.ε ≤ 4 * R / P.ε := by gcongr <;> linarith
    have hpos : 0 < 2 + 2 * R / P.ε := by
      have := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hR0) hε.le; linarith
    have hl := Real.log_le_log hpos (by linarith : 2 + 2 * R / P.ε ≤ 2 + 4 * R / P.ε)
    linarith
  have hlog2 : 1 + Real.log (1 + 2 * R / P.ε) ≤ Λ := by
    have h4 : 2 * R / P.ε ≤ 4 * R / P.ε := by gcongr <;> linarith
    have hpos : 0 < 1 + 2 * R / P.ε := by
      have := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hR0) hε.le; linarith
    have hl := Real.log_le_log hpos (by linarith : 1 + 2 * R / P.ε ≤ 2 + 4 * R / P.ε)
    linarith
  have hxR : ∀ x : Pos, ‖x‖ ≤ (N : ℝ) ^ ((2 * Dd : ℕ) : ℝ) → ‖x‖ ≤ R := by
    intro x hx; rwa [Real.rpow_natCast] at hx
  -- box bound for the signed estimate
  have hBoxG : ∀ u ∈ Icc 0 t, ∀ x v : Pos, Work.Box N (2 * Dd) x v →
      ‖Work.Hg (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u x v‖ +
        P.U * ‖iteratedFDeriv ℝ 3 (fun v => (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u (x, v)) v‖ ≤
        Ccg * Λ * s ^ 2 / (U * w ^ 2) * (1 + P.U / w) := by
    intro u hu x v hb
    exact hCcg P.ε U w s M σ σ' a 𝒞 X V R Λ hSl hlog1 u (fun m hm e he => (hbox1 u hu m hm e he).2)
      x v (hxR x hb.1) P.U hP0.le
  have hT : Work.Test t (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2) J :=
    cp_g_test t P.ε U w s M σ σ' a 𝒞 X V hSl J hJ hσJ hC1
  have hZ := hSU ζ hζ hCz N hN hN2 P A entry γ t hD (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2)
    J (Ccg * Λ * s ^ 2 / (U * w ^ 2) * (1 + P.U / w)) hT hBoxG
  have hBalI := hBal N ζ hζ A entry γ t P U s w Vb Λ R L M σ σ' a 𝒞 X V Xd Vd J ht0 hD.system hSl hσ
    hJ hσJ hC1 hContOn hder hbox1 hγb hVb hΛ1 hΛ hLw
  rw [← hsdef] at hZ
  -- basic facts
  have hmemA : ∀ u i, i ∈ Sparse.members A entry u → i ∈ A := fun u i hi => (Finset.mem_filter.1 hi).1
  have hcpos : 0 ≤ C3 * Λ * (s ^ 2 / w ^ 2) :=
    mul_nonneg (mul_nonneg hC30 (by linarith)) (div_nonneg (sq_nonneg s) (sq_nonneg w))
  have hgain : 0 ≤ Work.gain P N := by
    unfold Work.gain
    have hk : 0 ≤ P.k := by linarith
    have h3 := Real.rpow_nonneg hk (3 / 2 : ℝ)
    exact add_nonneg (mul_nonneg (mul_nonneg h3 hP0.le) hs0) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  -- the pair integrand after the sum over the ordered pairs
  obtain ⟨G3, hG3⟩ : ∃ G3 : ℝ → ℝ, ∀ u, G3 u = ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).erase i, Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) *
        (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 + s ^ 2 *
          ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε))) :=
    ⟨_, fun u => rfl⟩
  have hG3nn : ∀ u, 0 ≤ G3 u := by
    intro u
    rw [hG3 u]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => mul_nonneg
      (hmu0 _ (div_nonneg (norm_nonneg _) hε.le))
      (add_nonneg (cp_Qp_nonneg hε u _ _) (mul_nonneg (sq_nonneg s) (add_nonneg (div_nonneg (hAAnn u) hU.le) hBc0)))
  have hG3int : IntervalIntegrable G3 volume 0 t := by
    have h := cp_p1 N A entry γ P.ε U w s t (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε) M σ σ' a 𝒞 X V
      hSl ht0 hσ hCont hγc
    convert h using 1
    funext u
    exact hG3 u
  -- (pairs) the Hessian transport term, pointwise off J
  have hPDpt : ∀ u ∈ Ioo 0 t, u ∉ J → (∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), s ^ 2 *
        Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) *
          ‖Work.DHg (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u (γ u l).1 (γ u l).2‖) ≤
      (C3 * Λ * (s ^ 2 / w ^ 2)) * G3 u := by
    intro u hu huJ
    have hut : u ∈ Icc 0 t := Ioo_subset_Icc_self hu
    have hh : ∀ l, 0 ≤ cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u l).1 (γ u l).2 + s ^ 2 *
        ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε)) :=
      fun l => add_nonneg (cp_Qp_nonneg hε u _ _)
        (mul_nonneg (sq_nonneg s) (add_nonneg (div_nonneg (hAAnn u) hU.le) hBc0))
    have hpt : ∀ i ∈ Sparse.members A entry u, ∀ l ∈ Sparse.members A entry u,
        s ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) *
          ‖Work.DHg (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u (γ u l).1 (γ u l).2‖ ≤
        (C3 * Λ * (s ^ 2 / w ^ 2)) * (Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) *
          (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u l).1 (γ u l).2 + s ^ 2 *
            ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε)))) := by
      intro i _ l hl
      have hxl : ‖(γ u l).1‖ ≤ R := hγb u hut l (hmemA u l hl)
      have hb := hC3 P.ε U w s Vb Λ (2 * R) L M σ σ' a 𝒞 X V Xd Vd u (γ u l).1 (γ u l).2 hSl hVb hΛ1 hlog2
        hLw
        (fun m hm => ⟨fun h => huJ (by rw [h]; exact (hσJ m hm).1),
          fun h => huJ (by rw [h]; exact (hσJ m hm).2)⟩)
        (fun m hm e he => (hder u hu huJ m hm e he).1)
        (fun m hm e he => (hder u hu huJ m hm e he).2.1)
        (fun m hm e he => le_trans (norm_sub_le _ _) (by linarith [(hbox1 u hut m hm e he).2]))
        (fun m hm e he => (hder u hu huJ m hm e he).2.2.1)
        (fun m hm e he => by
          have h16 := (hder u hu huJ m hm e he).2.2.2
          have hn := norm_nonneg (Xd m e u - V m e u)
          nlinarith)
        (fun m hm e he => hbox2 u hut m hm e he)
      have hm2 : 0 ≤ s ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) :=
        mul_nonneg (sq_nonneg s) (hmu0 _ (div_nonneg (norm_nonneg _) hε.le))
      exact le_trans (mul_le_mul_of_nonneg_left hb hm2) (le_of_eq (by ring))
    have hsw := cp_sum_erase_swap (Sparse.members A entry u)
      (fun i l => Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε))
      (fun i l => by rw [norm_sub_rev])
      (fun l => cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u l).1 (γ u l).2 + s ^ 2 *
        ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε)))
    calc _ ≤ ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).erase i,
          (C3 * Λ * (s ^ 2 / w ^ 2)) * (Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) *
            (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u l).1 (γ u l).2 + s ^ 2 *
              ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε)))) := by
          apply Finset.sum_le_sum
          intro i hi
          refine le_trans (Finset.sum_le_sum fun l hl => hpt i hi l (Finset.mem_filter.1 hl).1) ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun l hl => Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hl).2.ne', (Finset.mem_filter.1 hl).1⟩)
            (fun l hl _ => mul_nonneg hcpos (mul_nonneg (hmu0 _ (div_nonneg (norm_nonneg _) hε.le))
              (hh l)))
      _ = (C3 * Λ * (s ^ 2 / w ^ 2)) * ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).erase i,
          Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) *
            (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u l).1 (γ u l).2 + s ^ 2 *
              ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε))) := by
          simp only [Finset.mul_sum]
      _ = (C3 * Λ * (s ^ 2 / w ^ 2)) * ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).erase i,
          Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) *
            (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 + s ^ 2 *
              ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε))) := by
          rw [hsw]
      _ = (C3 * Λ * (s ^ 2 / w ^ 2)) * G3 u := by rw [hG3 u]
  -- the pair term of the signed estimate: integrated
  have hPD : Work.pairs (Sparse.members A entry) t (fun u i l => s ^ 2 *
      Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) *
        ‖Work.DHg (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u (γ u l).1 (γ u l).2‖) ≤
      C3 * Λ * ((s ^ 2 / w ^ 2) * ∫ u in (0 : ℝ)..t, G3 u) := by
    unfold Work.pairs
    refine (cp_int_mono _ _ t ht0 J ((hG3int).const_mul (C3 * Λ * (s ^ 2 / w ^ 2)))
      (fun u => mul_nonneg hcpos (hG3nn u)) (fun u hu hJu => hPDpt u hu hJu)).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul]
    ring
  -- the balance pair term, pointwise
  have hc5 : 0 ≤ C5 * (s ^ 2 / w ^ 2) := mul_nonneg hC50 (div_nonneg (sq_nonneg s) (sq_nonneg w))
  have hIBpt : ∀ u : ℝ, (∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).erase i, ‖(γ u i).1 - (γ u l).1‖ *
        Sparse.pairF ζ P.ε (γ u) i l *
          (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w) +
            s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2))) ≤
      (C5 * (s ^ 2 / w ^ 2)) * G3 u := by
    intro u
    rw [hG3 u]
    calc _ ≤ ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).erase i,
          (C5 * (s ^ 2 / w ^ 2)) * (Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) *
            (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 + s ^ 2 *
              ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε)))) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro l _
          exact le_of_le_of_eq
            (hC5 ζ hζ N P.ε hε (γ u) i l s w U _ _ _ hs2 hw hwU hU (cp_Qp_nonneg hε u _ _) (hAAnn u) hBc0)
            (by ring)
      _ = (C5 * (s ^ 2 / w ^ 2)) * ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).erase i,
          Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) *
            (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 + s ^ 2 *
              ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε))) := by
          simp only [Finset.mul_sum]
  have hPb : ∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).erase i, ‖(γ u i).1 - (γ u l).1‖ *
        Sparse.pairF ζ P.ε (γ u) i l *
          (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w) +
            s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2)) ≤
      C5 * ((s ^ 2 / w ^ 2) * ∫ u in (0 : ℝ)..t, G3 u) := by
    refine (cp_int_mono _ _ t ht0 J ((hG3int).const_mul (C5 * (s ^ 2 / w ^ 2)))
      (fun u => mul_nonneg hc5 (hG3nn u)) (fun u _ _ => hIBpt u)).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul]
    ring
  -- the jump terms, at the endpoints only
  have hTJ : M.image σ ∪ M.image σ' ⊆ J := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h; exact (hσJ m hm).1
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h; exact (hσJ m hm).2
  have hJzero : ∀ t' ∈ J, t' ∉ M.image σ ∪ M.image σ' →
      (∑ i ∈ Sparse.members A entry t', ∑ l ∈ (Sparse.members A entry t').filter (fun l => i < l),
        s ^ 2 * Sparse.mu (‖(γ t' i).1 - (γ t' l).1‖ / P.ε) *
          ‖Work.jump (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2) t' (γ t' l).1 (γ t' l).2‖) = 0 := by
    intro t' ht' hnot
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro l hl
    have hxl : ‖(γ t' l).1‖ ≤ R := hγb t' (hJ t' ht') l (hmemA t' l (Finset.mem_filter.1 hl).1)
    have hj := (hC4 P.ε U w s t R Λ t' M σ σ' a 𝒞 X V (γ t' l).1 (γ t' l).2 hSl ht0 hσ hCont
      (fun u hu m hm e he => (hbox1 u hu m hm e he).2) hlog1 hxl).2 hnot
    rw [hj, ContinuousLinearMap.opNorm_zero, mul_zero]
  have hFt : ∀ τ ∈ M.image σ ∪ M.image σ', (∑ i ∈ Sparse.members A entry τ,
      ∑ l ∈ (Sparse.members A entry τ).filter (fun l => i < l),
        s ^ 2 * Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) *
          ‖Work.jump (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2) τ (γ τ l).1 (γ τ l).2‖) ≤
      (C4 * Λ * (s ^ 2 / w ^ 2)) * ∑ i ∈ Sparse.members A entry τ,
        ∑ l ∈ (Sparse.members A entry τ).erase i, Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) * (s ^ 2 / U) := by
    intro τ hτ
    have hτJ : τ ∈ Icc 0 t := hJ τ (hTJ hτ)
    have hc' : 0 ≤ C4 * Λ * (s ^ 2 / w ^ 2) :=
      mul_nonneg (mul_nonneg hC40 (by linarith)) (div_nonneg (sq_nonneg s) (sq_nonneg w))
    have hterm : ∀ i ∈ Sparse.members A entry τ, ∀ l ∈ Sparse.members A entry τ,
        s ^ 2 * Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) *
          ‖Work.jump (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2) τ (γ τ l).1 (γ τ l).2‖ ≤
        (C4 * Λ * (s ^ 2 / w ^ 2)) * (Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) * (s ^ 2 / U)) := by
      intro i _ l hl
      have hxl : ‖(γ τ l).1‖ ≤ R := hγb τ hτJ l (hmemA τ l hl)
      have hj := (hC4 P.ε U w s t R Λ τ M σ σ' a 𝒞 X V (γ τ l).1 (γ τ l).2 hSl ht0 hσ hCont
        (fun u hu m hm e he => (hbox1 u hu m hm e he).2) hlog1 hxl).1
      have hm2 : 0 ≤ s ^ 2 * Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) :=
        mul_nonneg (sq_nonneg s) (hmu0 _ (div_nonneg (norm_nonneg _) hε.le))
      exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hj hm2) (by ring)
    calc _ ≤ ∑ i ∈ Sparse.members A entry τ, ∑ l ∈ (Sparse.members A entry τ).erase i,
          (C4 * Λ * (s ^ 2 / w ^ 2)) * (Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) * (s ^ 2 / U)) := by
          apply Finset.sum_le_sum
          intro i hi
          refine le_trans (Finset.sum_le_sum fun l hl => hterm i hi l (Finset.mem_filter.1 hl).1) ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun l hl => Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hl).2.ne', (Finset.mem_filter.1 hl).1⟩)
            (fun l hl _ => mul_nonneg hc' (mul_nonneg (hmu0 _ (div_nonneg (norm_nonneg _) hε.le))
              (div_nonneg (sq_nonneg s) hU.le)))
      _ = (C4 * Λ * (s ^ 2 / w ^ 2)) * ∑ i ∈ Sparse.members A entry τ,
          ∑ l ∈ (Sparse.members A entry τ).erase i, Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) * (s ^ 2 / U) := by
          simp only [Finset.mul_sum]
  have hJT : (∑ t' ∈ J, ∑ i ∈ Sparse.members A entry t', ∑ l ∈ (Sparse.members A entry t').filter (fun l => i < l),
        s ^ 2 * Sparse.mu (‖(γ t' i).1 - (γ t' l).1‖ / P.ε) *
          ‖Work.jump (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2) t' (γ t' l).1 (γ t' l).2‖) ≤
      C4 * Λ * ((s ^ 2 / w ^ 2) * ∑ τ ∈ M.image σ ∪ M.image σ', ∑ i ∈ Sparse.members A entry τ,
        ∑ l ∈ (Sparse.members A entry τ).erase i, Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) * (s ^ 2 / U)) := by
    rw [← Finset.sum_subset hTJ (fun t' ht' hnot => hJzero t' ht' hnot)]
    calc _ ≤ ∑ τ ∈ M.image σ ∪ M.image σ', (C4 * Λ * (s ^ 2 / w ^ 2)) * ∑ i ∈ Sparse.members A entry τ,
          ∑ l ∈ (Sparse.members A entry τ).erase i, Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) * (s ^ 2 / U) :=
          Finset.sum_le_sum fun τ hτ => hFt τ hτ
      _ = (C4 * Λ * (s ^ 2 / w ^ 2)) * ∑ τ ∈ M.image σ ∪ M.image σ', ∑ i ∈ Sparse.members A entry τ,
          ∑ l ∈ (Sparse.members A entry τ).erase i, Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) * (s ^ 2 / U) := by
          rw [Finset.mul_sum]
      _ = C4 * Λ * ((s ^ 2 / w ^ 2) * ∑ τ ∈ M.image σ ∪ M.image σ', ∑ i ∈ Sparse.members A entry τ,
          ∑ l ∈ (Sparse.members A entry τ).erase i, Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) * (s ^ 2 / U)) := by
          ring
  -- assembly
  have hZ' : |Work.Zv ζ P A entry γ t (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2)| ≤
      Ccg * Λ * ((N : ℝ) ^ δ' * ((s ^ 2 / (U * w ^ 2)) * (1 + P.U / w) * Work.gain P N)) +
        CS * (C3 * Λ * ((s ^ 2 / w ^ 2) * ∫ u in (0 : ℝ)..t, G3 u) +
          C4 * Λ * ((s ^ 2 / w ^ 2) * ∑ τ ∈ M.image σ ∪ M.image σ', ∑ i ∈ Sparse.members A entry τ,
            ∑ l ∈ (Sparse.members A entry τ).erase i, Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) * (s ^ 2 / U))) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hPD hJT) hCS0.le
    have e : (N : ℝ) ^ δ' * (Ccg * Λ * s ^ 2 / (U * w ^ 2) * (1 + P.U / w)) * Work.gain P N =
        Ccg * Λ * ((N : ℝ) ^ δ' * ((s ^ 2 / (U * w ^ 2)) * (1 + P.U / w) * Work.gain P N)) := by ring
    linarith [hZ, h1, e]
  have hA1 : 0 ≤ ((M.card : ℝ) * (A.card : ℝ) * s ^ 2 / U) :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg s)) hU.le
  have hA2 : 0 ≤ s ^ 2 / (U * w) * ∫ u in (0 : ℝ)..t,
      ∑ i ∈ Sparse.members A entry u, ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖ :=
    mul_nonneg (div_nonneg (sq_nonneg s) (mul_nonneg hU.le hw.le))
      (intervalIntegral.integral_nonneg ht0 fun u _ => Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hA3 : 0 ≤ (N : ℝ) ^ δ' * ((s ^ 2 / (U * w ^ 2)) * (1 + P.U / w) * Work.gain P N) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) δ')
      (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg s) (mul_nonneg hU.le (sq_nonneg w)))
        (by have := div_nonneg hP0.le hw.le; linarith)) hgain)
  have hA4 : 0 ≤ (s ^ 2 / w ^ 2) * ∫ u in (0 : ℝ)..t, G3 u :=
    mul_nonneg (div_nonneg (sq_nonneg s) (sq_nonneg w))
      (intervalIntegral.integral_nonneg ht0 fun u _ => hG3nn u)
  have hA5 : 0 ≤ (s ^ 2 / w ^ 2) * ∑ τ ∈ M.image σ ∪ M.image σ', ∑ i ∈ Sparse.members A entry τ,
      ∑ l ∈ (Sparse.members A entry τ).erase i, Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) * (s ^ 2 / U) :=
    mul_nonneg (div_nonneg (sq_nonneg s) (sq_nonneg w)) (Finset.sum_nonneg fun τ _ =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
        mul_nonneg (hmu0 _ (div_nonneg (norm_nonneg _) hε.le)) (div_nonneg (sq_nonneg s) hU.le))
  have hKnn : 0 ≤ Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4) :=
    add_nonneg (div_nonneg (mul_nonneg hVb (by linarith)) (sq_nonneg U))
      (mul_nonneg (add_nonneg (add_nonneg (div_nonneg zero_le_one hε.le) (div_nonneg (by linarith) hε.le))
        (div_nonneg (mul_nonneg hVb (by linarith)) (sq_nonneg U))) (Real.exp_pos _).le)
  have hKt : 0 ≤ ((A.card : ℝ) * t * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) *
      Real.exp (-L ^ 2 / 4))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ht0) (sq_nonneg s)) hKnn
  have hI3eq : ∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).erase i,
        Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) *
          (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2
            + s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U
              + Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε))
      = ∫ u in (0 : ℝ)..t, G3 u := by
    apply intervalIntegral.integral_congr
    intro u _
    simp only [hG3 u, add_assoc]
  have key := cp_combine CB CS C3 C4 C5 Ccg Λ (1 + CB * (1 + C5 + Ccg + CS * (Ccg + C3 + C4)))
    ((M.card : ℝ) * (A.card : ℝ) * s ^ 2 / U) (s ^ 2 / (U * w) * ∫ u in (0 : ℝ)..t,
      ∑ i ∈ Sparse.members A entry u, ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖)
    ((N : ℝ) ^ δ' * ((s ^ 2 / (U * w ^ 2)) * (1 + P.U / w) * Work.gain P N))
    ((s ^ 2 / w ^ 2) * ∫ u in (0 : ℝ)..t, G3 u)
    ((s ^ 2 / w ^ 2) * ∑ τ ∈ M.image σ ∪ M.image σ', ∑ i ∈ Sparse.members A entry τ,
      ∑ l ∈ (Sparse.members A entry τ).erase i, Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) * (s ^ 2 / U))
    _ _
    (|Work.Zv ζ P A entry γ t (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2)|)
    ((A.card : ℝ) * t * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4)))
    hCB0 hCS0.le hC30 hC40 hC50 hCcg0 hΛ1 (by linarith) hA1 hA2 hA3 hA4 hA5 hKt
    (hBalI.trans_eq (by ring)) hZ' hPb
  rw [hI3eq]
  refine le_trans key (le_of_eq ?_)
  ring

end ChaosF.Proofs
