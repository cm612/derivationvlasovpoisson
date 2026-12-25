module

public import ChaosF.Section3.Proofs.CpBalA
public import ChaosF.Section3.Proofs.CpBalB4
public import ChaosF.Section3.Proofs.CpPC
public import ChaosF.Section3.Proofs.CpCont
public import ChaosF.Section3.Proofs.CpBalInt

/-! # Part F, Section 3: the integrated balance (FILE CpBalB, prefix `cp_`)

`cp_balance` integrates the pointwise balance `cp_bal_point` over `[0, t]`. The integrability of the
four non-derivative terms is stated in `cp_int_Q`, `cp_int_acc`, `cp_int_sgn`, `cp_int_pair`
(proofs in `CpBalInt`, by piecewise continuity `cp_PC`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Integrability of the quadratic term `Q`. -/
theorem cp_int_Q {N : ℕ} (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (P : Work.Pars) (A : Finset (Fin N))
    (entry : Fin N → ℝ) (γ : ℝ → Config N) (t s w U : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos)
    (hγ : Sparse.IsSystem ζ P.ε Finset.univ 0 t γ (fun _ _ => 0))
    (hS : cp_Slabs P.ε U w M σ σ' a) (ht : 0 ≤ t)
    (hXV : ∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousOn (X m e) (Icc 0 t) ∧ ContinuousOn (V m e) (Icc 0 t)) :
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u,
      cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2) volume 0 t := by
  have hε : 0 < P.ε := hS.pos.1
  have hγc : ∀ i : Fin N, ContinuousOn (fun u => (γ u i).1) (Icc 0 t) ∧
      ContinuousOn (fun u => (γ u i).2) (Icc 0 t) := fun i => cp_IS_cont hγ i
  have hmain : cp_PC t (fun u => ∑ i ∈ A, if entry i ≤ u then
      cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 else 0) :=
    cp_PC_sum A _ fun i _ => cp_PC_ite_le (entry i) (cp_PC_Qp' hε M σ σ' a 𝒞 X
      (fun m hm e he => (hXV m hm e he).1) (fun u => (γ u i).1) (fun u => (γ u i).2)
      (hγc i).1 (hγc i).2)
  exact cp_PC.intervalIntegrable_of (cp_PC_congr (fun u => cp_mem_sum A entry u
    (fun i => cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2)) hmain) (le_refl 0) ht (le_refl t)

/-- Integrability of the exterior acceleration sum. -/
theorem cp_int_acc {N : ℕ} (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (P : Work.Pars) (A : Finset (Fin N))
    (entry : Fin N → ℝ) (γ : ℝ → Config N) (t s w U : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos)
    (hγ : Sparse.IsSystem ζ P.ε Finset.univ 0 t γ (fun _ _ => 0))
    (hS : cp_Slabs P.ε U w M σ σ' a) (ht : 0 ≤ t)
    (hXV : ∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousOn (X m e) (Icc 0 t) ∧ ContinuousOn (V m e) (Icc 0 t)) :
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u,
      ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖) volume 0 t := by
  have hε : 0 < P.ε := hS.pos.1
  have hγc : ∀ i : Fin N, ContinuousOn (fun u => (γ u i).1) (Icc 0 t) := fun i =>
    (cp_IS_cont hγ i).1
  have hmain : cp_PC t (fun u => ∑ i ∈ A, if entry i ≤ u then
      ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖ else 0) :=
    cp_PC_sum A _ fun i _ => cp_PC_ite_le (entry i) (cp_PC_norm (cp_acc_pc hζ hε A entry γ hγc i))
  exact cp_PC.intervalIntegrable_of (cp_PC_congr (fun u => cp_mem_sum A entry u
    (fun i => ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖)) hmain) (le_refl 0) ht (le_refl t)

/-- Integrability of the signed velocity term (the integrand of `Work.Zv`). -/
theorem cp_int_sgn {N : ℕ} (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (P : Work.Pars) (A : Finset (Fin N))
    (entry : Fin N → ℝ) (γ : ℝ → Config N) (t s w U : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos)
    (hγ : Sparse.IsSystem ζ P.ε Finset.univ 0 t γ (fun _ _ => 0))
    (hS : cp_Slabs P.ε U w M σ σ' a) (ht : 0 ≤ t)
    (hXV : ∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousOn (X m e) (Icc 0 t) ∧ ContinuousOn (V m e) (Icc 0 t)) :
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
        (fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u i).2
          - fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u l).2)
          (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) volume 0 t := by
  have hε : 0 < P.ε := hS.pos.1
  have hU : U ≠ 0 := hS.pos.2.2.2.ne'
  have hγc : ∀ i : Fin N, ContinuousOn (fun u => (γ u i).1) (Icc 0 t) ∧
      ContinuousOn (fun u => (γ u i).2) (Icc 0 t) := fun i => cp_IS_cont hγ i
  have hmain : cp_PC t (fun u => ∑ i ∈ A, if entry i ≤ u then ∑ l ∈ A, if entry l ≤ u then
      (if i < l then cp_Tsgn ζ P.ε U s w M σ σ' a 𝒞 X V γ u i l else 0) else 0 else 0) :=
    cp_PC_pairs A entry (fun i l u => if i < l then cp_Tsgn ζ P.ε U s w M σ σ' a 𝒞 X V γ u i l
      else 0) (fun i l => cp_PC_ite_prop (i < l) (cp_Tsgn_pc hζ hε hU M σ σ' a 𝒞 X V hXV γ hγc i l))
  exact cp_PC.intervalIntegrable_of (cp_PC_congr (fun u => cp_mem_lt A entry u
    (fun i l => cp_Tsgn ζ P.ε U s w M σ σ' a 𝒞 X V γ u i l)) hmain) (le_refl 0) ht (le_refl t)

/-- Integrability of the pair term. -/
theorem cp_int_pair {N : ℕ} (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (P : Work.Pars) (A : Finset (Fin N))
    (entry : Fin N → ℝ) (γ : ℝ → Config N) (t s w U : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos)
    (hγ : Sparse.IsSystem ζ P.ε Finset.univ 0 t γ (fun _ _ => 0))
    (hS : cp_Slabs P.ε U w M σ σ' a) (ht : 0 ≤ t)
    (hXV : ∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousOn (X m e) (Icc 0 t) ∧ ContinuousOn (V m e) (Icc 0 t)) :
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).erase i, ‖(γ u i).1 - (γ u l).1‖ * Sparse.pairF ζ P.ε (γ u) i l
        * (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w)
          + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2))) volume 0 t := by
  have hε : 0 < P.ε := hS.pos.1
  have hγc : ∀ i : Fin N, ContinuousOn (fun u => (γ u i).1) (Icc 0 t) ∧
      ContinuousOn (fun u => (γ u i).2) (Icc 0 t) := fun i => cp_IS_cont hγ i
  have hmain : cp_PC t (fun u => ∑ i ∈ A, if entry i ≤ u then ∑ l ∈ A, if entry l ≤ u then
      (if l ≠ i then cp_Pterm ζ P.ε s w U M σ σ' a 𝒞 X γ u i l else 0) else 0 else 0) :=
    cp_PC_pairs A entry (fun i l u => if l ≠ i then cp_Pterm ζ P.ε s w U M σ σ' a 𝒞 X γ u i l
      else 0) (fun i l => cp_PC_ite_prop (l ≠ i) (cp_Pterm_pc hζ hε M σ σ' a 𝒞 X
        (fun m hm e he => (hXV m hm e he).1) γ hγc i l))
  exact cp_PC.intervalIntegrable_of (cp_PC_congr (fun u => cp_mem_erase A entry u
    (fun i l => cp_Pterm ζ P.ε s w U M σ σ' a 𝒞 X γ u i l)) hmain) (le_refl 0) ht (le_refl t)

theorem cp_balance : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (ζ : ℝ → ℝ) (hζ : Cutoff ζ)
    (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t : ℝ) (P : Work.Pars)
    (U s w Vb Λ R L : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X V Xd Vd : ℕ → cp_Lat → ℝ → Pos) (J : Finset ℝ),
    0 ≤ t → Sparse.IsSystem ζ P.ε Finset.univ 0 t γ (fun _ _ => 0) → cp_Slabs P.ε U w M σ σ' a →
    (∀ m ∈ M, 0 ≤ σ m ∧ σ' m ≤ t) → (∀ x ∈ J, x ∈ Icc 0 t) → (∀ m ∈ M, σ m ∈ J ∧ σ' m ∈ J) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, ∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ t →
      Disjoint (Ioo a' b') (J : Set ℝ) →
      ContDiffOn ℝ 1 (X m e) (Icc a' b') ∧ ContDiffOn ℝ 1 (V m e) (Icc a' b')) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousOn (X m e) (Icc 0 t) ∧ ContinuousOn (V m e) (Icc 0 t)) →
    (∀ u ∈ Ioo 0 t, u ∉ J → ∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e u) u ∧
      HasDerivAt (V m e) (Vd m e u) u ∧ ‖Vd m e u‖ ≤ Vb ∧
      16 * Λ * ‖Xd m e u - V m e u‖ ≤ U / 8) →
    (∀ u ∈ Icc 0 t, ∀ m ∈ M, ∀ e ∈ 𝒞 m, U / 4 ≤ ‖w • (mx_pt e).2 - V m e u‖ ∧
      ‖X m e u‖ ≤ R) →
    (∀ u ∈ Icc 0 t, ∀ i ∈ A, ‖(γ u i).1‖ ≤ R) → 0 ≤ Vb → 1 ≤ Λ →
    1 + Real.log (2 + 4 * R / P.ε) ≤ Λ → L ^ 2 * w ≤ U / 16 →
    ∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members A entry u,
        cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 ≤
      C * Λ * (M.card * A.card * s ^ 2 / U
        + s ^ 2 / (U * w) * (∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members A entry u,
            ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖)
        + ∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members A entry u,
            ∑ l ∈ (Sparse.members A entry u).erase i, ‖(γ u i).1 - (γ u l).1‖
              * Sparse.pairF ζ P.ε (γ u) i l
              * (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w)
                + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹)
                  / (U * w ^ 2)))
      + C * |Work.Zv ζ P A entry γ t (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2)|
      + C * A.card * t * s ^ 2 * (Vb * Λ / U ^ 2
          + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := cp_bal_point
  obtain ⟨C₂, hC₂0, hC₂⟩ := cp_iv
  refine ⟨1040 * C₂ + 520 * C₁ + 520, by positivity, ?_⟩
  intro N ζ hζ A entry γ t P U s w Vb Λ R L M σ σ' a 𝒞 X V Xd Vd J ht hγ hS hσ hJ hσJ hC1 hXV hder hpt hγR hVb hΛ1 hlog hL
  have hε : 0 < P.ε := hS.pos.1
  have hw : 0 < w := hS.pos.2.1
  have hU : 0 < U := hS.pos.2.2.2
  have hEE0 : 0 ≤ Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4) := by
    have h1 : 0 ≤ Vb * Λ / U ^ 2 := div_nonneg (mul_nonneg hVb (by linarith)) (sq_nonneg _)
    have h2 : 0 ≤ 1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2 := by
      have a1 : 0 ≤ 1 / P.ε := one_div_nonneg.2 hε.le
      have a2 : 0 ≤ Λ / P.ε := div_nonneg (by linarith) hε.le
      linarith
    exact add_nonneg h1 (mul_nonneg h2 (Real.exp_pos _).le)
  -- the set of times where the pointwise balance is used
  have hfin : ({0, t} ∪ (J : Set ℝ)).Finite := (Set.toFinite _).union J.finite_toSet
  have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ ({0, t} ∪ (J : Set ℝ)) :=
    measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero volume)
  -- pointwise balance (for `u ∈ (0, t) \ J`)
  have hpw : ∀ u ∈ Ioo 0 t, u ∉ J →
      (1 / 520) * ∑ i ∈ Sparse.members A entry u,
          cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2
        ≤ ∑ i ∈ Sparse.members A entry u,
            cp_Dtot ζ P.ε U s w M σ σ' a 𝒞 X V (fun m e => Xd m e u) (fun m e => Vd m e u) u (γ u) i
          + C₁ * (A.card : ℝ) * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4))
          + C₁ * Λ * s ^ 2 / (U * w) * ∑ i ∈ Sparse.members A entry u, ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖
          - ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
              (fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u i).2
                - fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u l).2)
                (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))
          + C₁ * Λ * ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).erase i,
              ‖(γ u i).1 - (γ u l).1‖ * Sparse.pairF ζ P.ε (γ u) i l
                * (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w)
                  + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2)) := by
    intro u hu huJ
    have hu' : u ∈ Icc 0 t := Ioo_subset_Icc_self hu
    have hneq : ∀ m ∈ M, u ≠ σ m ∧ u ≠ σ' m := fun m hm =>
      ⟨fun h => huJ (h ▸ (hσJ m hm).1), fun h => huJ (h ▸ (hσJ m hm).2)⟩
    have hd := hder u hu huJ
    have hmain := hC₁ N ζ (Sparse.members A entry u) (γ u) P.ε U w s Vb Λ L R M σ σ' a 𝒞 X V
      (fun m e => Xd m e u) (fun m e => Vd m e u) u hS hVb hΛ1 hlog hL hneq
      (fun m hm e he => (hd m hm e he).1) (fun m hm e he => (hd m hm e he).2.1)
      (fun m hm e he => (hd m hm e he).2.2.1) (fun m hm e he => (hd m hm e he).2.2.2)
      (fun m hm e he => (hpt u hu' m hm e he).1) (fun i hi => hγR u hu' i (Finset.mem_filter.1 hi).1)
      (fun m hm e he => (hpt u hu' m hm e he).2)
    have hcard : ((Sparse.members A entry u).card : ℝ) ≤ A.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have hK : C₁ * ((Sparse.members A entry u).card : ℝ) * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4))
        ≤ C₁ * (A.card : ℝ) * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4)) := by
      gcongr
    linarith [hmain, hK]
  -- integrability of the terms
  have hIQ := cp_int_Q ζ hζ P A entry γ t s w U M σ σ' a 𝒞 X V hγ hS ht hXV
  have hIC := cp_int_acc ζ hζ P A entry γ t s w U M σ σ' a 𝒞 X V hγ hS ht hXV
  have hIS := cp_int_sgn ζ hζ P A entry γ t s w U M σ σ' a 𝒞 X V hγ hS ht hXV
  have hIP := cp_int_pair ζ hζ P A entry γ t s w U M σ σ' a 𝒞 X V hγ hS ht hXV
  obtain ⟨hID, hDb⟩ := hC₂ N ζ hζ P.ε U s w Vb Λ R L t A entry γ M σ σ' a 𝒞 X V Xd Vd J
    hγ hS ht hσ hVb hΛ1 hlog hL hXV hder hpt hγR
  have hK : IntervalIntegrable (fun _ : ℝ => (C₁ * (A.card : ℝ) * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4)))) volume 0 t := intervalIntegrable_const
  have hR : IntervalIntegrable (fun u => (∑ i ∈ Sparse.members A entry u, cp_Dtot ζ P.ε U s w M σ σ' a 𝒞 X V (fun m e => Xd m e u) (fun m e => Vd m e u) u (γ u) i) + (C₁ * (A.card : ℝ) * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4))) + C₁ * Λ * s ^ 2 / (U * w) * (∑ i ∈ Sparse.members A entry u, ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖) - (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), (fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u i).2 - fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) + C₁ * Λ * (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).erase i, ‖(γ u i).1 - (γ u l).1‖ * Sparse.pairF ζ P.ε (γ u) i l * (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2)))) volume 0 t :=
    ((((hID.add hK).add (hIC.const_mul (C₁ * Λ * s ^ 2 / (U * w)))).sub hIS).add (hIP.const_mul (C₁ * Λ)))
  have hmono : ∫ u in (0:ℝ)..t, (1 / 520) * (∑ i ∈ Sparse.members A entry u, cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2) ≤ ∫ u in (0:ℝ)..t, (∑ i ∈ Sparse.members A entry u, cp_Dtot ζ P.ε U s w M σ σ' a 𝒞 X V (fun m e => Xd m e u) (fun m e => Vd m e u) u (γ u) i) + (C₁ * (A.card : ℝ) * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4))) + C₁ * Λ * s ^ 2 / (U * w) * (∑ i ∈ Sparse.members A entry u, ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖) - (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), (fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u i).2 - fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) + C₁ * Λ * (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).erase i, ‖(γ u i).1 - (γ u l).1‖ * Sparse.pairF ζ P.ε (γ u) i l * (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2))) :=
    intervalIntegral.integral_mono_ae_restrict ht (hIQ.const_mul _) hR (by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with u hu1 hu2
      have hu : u ∈ Ioo 0 t := ⟨lt_of_le_of_ne hu2.1 (fun e => hu1 (Or.inl (Or.inl e.symm))),
        lt_of_le_of_ne hu2.2 (fun e => hu1 (Or.inl (Or.inr e)))⟩
      exact hpw u hu (fun h => hu1 (Or.inr (Finset.mem_coe.2 h))))
  rw [intervalIntegral.integral_const_mul] at hmono
  have hsplit : ∫ u in (0:ℝ)..t, (∑ i ∈ Sparse.members A entry u, cp_Dtot ζ P.ε U s w M σ σ' a 𝒞 X V (fun m e => Xd m e u) (fun m e => Vd m e u) u (γ u) i) + (C₁ * (A.card : ℝ) * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4))) + C₁ * Λ * s ^ 2 / (U * w) * (∑ i ∈ Sparse.members A entry u, ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖) - (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), (fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u i).2 - fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) + C₁ * Λ * (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).erase i, ‖(γ u i).1 - (γ u l).1‖ * Sparse.pairF ζ P.ε (γ u) i l * (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2))) = (∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A entry u, cp_Dtot ζ P.ε U s w M σ σ' a 𝒞 X V (fun m e => Xd m e u) (fun m e => Vd m e u) u (γ u) i) + (C₁ * (A.card : ℝ) * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4))) * (t - 0)
      + C₁ * Λ * s ^ 2 / (U * w) * (∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A entry u, ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖) - (∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), (fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u i).2 - fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)))
      + C₁ * Λ * (∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).erase i, ‖(γ u i).1 - (γ u l).1‖ * Sparse.pairF ζ P.ε (γ u) i l * (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2))) := by
    rw [intervalIntegral.integral_add (((hID.add hK).add (hIC.const_mul _)).sub hIS) (hIP.const_mul _),
      intervalIntegral.integral_sub ((hID.add hK).add (hIC.const_mul _)) hIS,
      intervalIntegral.integral_add (hID.add hK) (hIC.const_mul _),
      intervalIntegral.integral_add hID hK, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hZ : Work.Zv ζ P A entry γ t (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2)
      = ∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), (fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u i).2 - fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) := rfl
  have hCnn : 0 ≤ ∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A entry u, ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖ :=
    intervalIntegral.integral_nonneg ht (fun u _ => Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hch : 0 ≤ charge N := by rw [show charge N = (N : ℝ)⁻¹ from rfl]; positivity
  have hPnn : 0 ≤ ∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).erase i, ‖(γ u i).1 - (γ u l).1‖ * Sparse.pairF ζ P.ε (γ u) i l * (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2)) := by
    refine intervalIntegral.integral_nonneg ht (fun u hu => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (norm_nonneg _)
        (mul_nonneg hch (norm_nonneg _))) (add_nonneg (div_nonneg (cp_Qp_nonneg_bal P.ε s w M σ σ' a 𝒞 X u _ _ hε) (mul_nonneg hU.le hw.le))
        (div_nonneg (mul_nonneg (sq_nonneg s) (cp_AA_nonneg hS u)) (mul_nonneg hU.le (sq_nonneg w)))))
  replace hmono := hmono.trans_eq hsplit
  clear hsplit
  have hsc : 0 ≤ Λ * (M.card * A.card * s ^ 2 / U) := mul_nonneg (by linarith)
    (div_nonneg (by positivity) hU.le)
  have hAt : 0 ≤ (A.card : ℝ) * t * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4)) :=
    mul_nonneg (by positivity) hEE0
  have hsY : 0 ≤ Λ * (s ^ 2 / (U * w)) * ∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A entry u, ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖ :=
    mul_nonneg (mul_nonneg (by linarith) (div_nonneg (sq_nonneg s) (mul_nonneg hU.le hw.le))) hCnn
  have hPY : 0 ≤ Λ * ∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).erase i, ‖(γ u i).1 - (γ u l).1‖ * Sparse.pairF ζ P.ε (γ u) i l * (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2)) := mul_nonneg (by linarith) hPnn
  have hC1 : 520 * C₁ ≤ (1040 * C₂ + 520 * C₁ + 520) := by linarith
  have hC2 : 1040 * C₂ ≤ (1040 * C₂ + 520 * C₁ + 520) := by linarith
  have hC3 : (520:ℝ) ≤ (1040 * C₂ + 520 * C₁ + 520) := by linarith
  have p1 := mul_le_mul_of_nonneg_right hC2 hsc
  have p2 := mul_le_mul_of_nonneg_right hC1 hAt
  have p3 := mul_le_mul_of_nonneg_right hC1 hsY
  have p4 := mul_le_mul_of_nonneg_right hC1 hPY
  have p5 := mul_le_mul_of_nonneg_right hC3 (abs_nonneg (Work.Zv ζ P A entry γ t (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2)))
  have p6 := neg_le_abs (Work.Zv ζ P A entry γ t (fun u p => cp_g P.ε U s w M σ σ' a 𝒞 X V u p.1 p.2))
  rw [hZ] at p5 p6 ⊢
  generalize hgFQ : (∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A entry u, cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2) = FQ at hmono hDb p1 p2 p3 p4 p5 p6 hCnn hPnn hsc ⊢
  generalize hgFD : (∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A entry u, cp_Dtot ζ P.ε U s w M σ σ' a 𝒞 X V (fun m e => Xd m e u) (fun m e => Vd m e u) u (γ u) i) = FD at hmono hDb p1 p2 p3 p4 p5 p6 hCnn hPnn hsc ⊢
  generalize hgFC : (∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A entry u, ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖) = FC at hmono hDb p1 p2 p3 p4 p5 p6 hCnn hPnn hsc ⊢
  generalize hgFS : (∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), (fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u i).2 - fderiv ℝ (fun v => cp_g P.ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) = FS at hmono hDb p1 p2 p3 p4 p5 p6 hCnn hPnn hsc ⊢
  generalize hgFP : (∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).erase i, ‖(γ u i).1 - (γ u l).1‖ * Sparse.pairF ζ P.ε (γ u) i l * (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2))) = FP at hmono hDb p1 p2 p3 p4 p5 p6 hCnn hPnn hsc ⊢
  have e1 : C₁ * Λ * s ^ 2 / (U * w) * FC = C₁ * (Λ * (s ^ 2 / (U * w)) * FC) := by ring
  rw [e1] at hmono
  have goal' : FQ ≤ (1040 * C₂ + 520 * C₁ + 520) * (Λ * (M.card * A.card * s ^ 2 / U)) +
      (1040 * C₂ + 520 * C₁ + 520) * (Λ * (s ^ 2 / (U * w)) * FC) + (1040 * C₂ + 520 * C₁ + 520) * (Λ * FP) +
      (1040 * C₂ + 520 * C₁ + 520) * |FS| + (1040 * C₂ + 520 * C₁ + 520) * (A.card * t * s ^ 2 *
        (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4))) := by
    linarith
  refine goal'.trans (le_of_eq ?_)
  ring

end ChaosF.Proofs
