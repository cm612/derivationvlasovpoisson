module

public import ChaosF.Section3.Proofs.CpBalB3b

/-! # Part F, Section 3: the transport term of the balance (FILE CpBalB4, prefix `cp_`)

Items (iv) of the plan: the transport derivative `cp_Dtot` summed over the members of `A` is a
finite sum over the slabs of the one-slab derivatives `cp_slabD`, each restricted to the time
window `[entry i, ∞) ∩ [σ m, σ' m)`. Its integral over `[0, t]` is at most `2 C Λ s² / U` per pair
(slab, particle); summing gives `(M.card · A.card)` terms. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Splitting the transport part `cp_Dg` over the slabs. -/
lemma cp_Dg_split {ε U s w : ℝ} (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X V : ℕ → cp_Lat → ℝ → Pos) (Xd Vd : ℕ → cp_Lat → Pos) (u : ℝ) (x v : Pos) :
    cp_Dg ε U s w M σ σ' a 𝒞 X V Xd Vd u x v
      = ∑ m ∈ M, if u ∈ Ico (σ m) (σ' m) then cp_Dg ε U s w {m} σ σ' a 𝒞 X V Xd Vd u x v else 0 := by
  unfold cp_Dg
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : u ∈ Ico (σ m) (σ' m)
  · simp only [Finset.filter_singleton, h, if_true, Finset.sum_singleton, Finset.mul_sum]
  · simp only [Finset.filter_singleton, h, if_false, mul_zero, Finset.sum_empty]

/-- Splitting the velocity derivative of `cp_g` over the slabs. -/
lemma cp_fderiv_split {ε U s w : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (u : ℝ) (x v acc : Pos) :
    fderiv ℝ (fun y => cp_g ε U s w M σ σ' a 𝒞 X V u x y) v acc
      = ∑ m ∈ M, if u ∈ Ico (σ m) (σ' m) then
          fderiv ℝ (fun y => cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u x y) v acc
        else 0 := by
  have hg : ∀ y, cp_g ε U s w M σ σ' a 𝒞 X V u x y
      = ∑ m ∈ M, if u ∈ Ico (σ m) (σ' m) then
          cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u x y else 0 := by
    intro y
    unfold cp_g
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : u ∈ Ico (σ m) (σ' m)
    · rw [if_pos h, ← cp_g_single m σ σ' a 𝒞 X V u x y h]
      unfold cp_g
      simp only [Finset.filter_singleton, h, if_true, Finset.sum_singleton]
    · simp [h]
  have hdiff : ∀ m ∈ M, DifferentiableAt ℝ (fun y => if u ∈ Ico (σ m) (σ' m) then
      cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u x y else 0) v := by
    intro m _
    by_cases h : u ∈ Ico (σ m) (σ' m)
    · simp only [h, if_true]
      unfold cp_slabF
      exact DifferentiableAt.const_mul
        (DifferentiableAt.fun_sum fun e _ => (cp_Psi_vel_diff hε hU (a m) w (σ m) e
          (u, X m e u, V m e u) x).differentiableAt) _
    · simp only [h, if_false]
      exact differentiableAt_const _
  rw [show (fun y => cp_g ε U s w M σ σ' a 𝒞 X V u x y) = fun y => ∑ m ∈ M,
      if u ∈ Ico (σ m) (σ' m) then cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u x y else 0
      from funext hg, fderiv_fun_sum hdiff]
  have key : ∀ (G : ℕ → Pos →L[ℝ] ℝ), (∑ m ∈ M, G m) acc = ∑ m ∈ M, G m acc := fun G => by
    have h := map_sum (ContinuousLinearMap.apply ℝ ℝ acc) G M
    simpa using h
  rw [key]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : u ∈ Ico (σ m) (σ' m)
  · simp only [h, if_true]
  · simp [h]

/-- The transport derivative of the members of `S`, split over the slabs. -/
lemma cp_Dtot_split (ζ : ℝ → ℝ) {ε U s w : ℝ} (hε : 0 < ε) (hU : U ≠ 0) {N : ℕ}
    (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat) (X V Xd Vd : ℕ → cp_Lat → ℝ → Pos)
    (u : ℝ) (Z : Config N) (i : Fin N) :
    cp_Dtot ζ ε U s w M σ σ' a 𝒞 X V (fun m e => Xd m e u) (fun m e => Vd m e u) u Z i
      = ∑ m ∈ M, if u ∈ Ico (σ m) (σ' m) then
          cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u (Z i).1 (Z i).2 (cp_acc ζ ε Z i) else 0 := by
  unfold cp_Dtot
  rw [cp_Dg_split, cp_fderiv_split hε hU, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : u ∈ Ico (σ m) (σ' m)
  · simp only [if_pos h, cp_slabD]
  · simp [h]

/-- One pair (particle, slab) of the transport term, restricted to the window of the particle. -/
noncomputable def cp_piece {N : ℕ} (ζ : ℝ → ℝ) (ε U s w : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V Xd Vd : ℕ → cp_Lat → ℝ → Pos) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (i : Fin N) (m : ℕ) (u : ℝ) : ℝ :=
  if entry i ≤ u ∧ u ∈ Ico (σ m) (σ' m) then
    cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u (γ u i).1 (γ u i).2 (cp_acc ζ ε (γ u) i)
  else 0

/-- A finite sum of interval integrable functions is interval integrable (pointwise sum). -/
lemma cp_intSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b := by
  have h' := IntervalIntegrable.sum s h
  rwa [Finset.sum_fn] at h'

/-- Item (iv): the integral of the transport term of the members, over `[0, t]`. -/
theorem cp_iv : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (ζ : ℝ → ℝ) (hζ : Cutoff ζ)
    (ε U s w Vb Λ R L t : ℝ) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat) (X V Xd Vd : ℕ → cp_Lat → ℝ → Pos)
    (J : Finset ℝ),
    Sparse.IsSystem ζ ε Finset.univ 0 t γ (fun _ _ => 0) → cp_Slabs ε U w M σ σ' a → 0 ≤ t →
    (∀ m ∈ M, 0 ≤ σ m ∧ σ' m ≤ t) → 0 ≤ Vb → 1 ≤ Λ →
    1 + Real.log (2 + 4 * R / ε) ≤ Λ → L ^ 2 * w ≤ U / 16 →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousOn (X m e) (Icc 0 t) ∧ ContinuousOn (V m e) (Icc 0 t)) →
    (∀ u ∈ Ioo 0 t, u ∉ J → ∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e u) u ∧
      HasDerivAt (V m e) (Vd m e u) u ∧ ‖Vd m e u‖ ≤ Vb ∧
      16 * Λ * ‖Xd m e u - V m e u‖ ≤ U / 8) →
    (∀ u ∈ Icc 0 t, ∀ m ∈ M, ∀ e ∈ 𝒞 m, U / 4 ≤ ‖w • (mx_pt e).2 - V m e u‖ ∧
      ‖X m e u‖ ≤ R) →
    (∀ u ∈ Icc 0 t, ∀ i ∈ A, ‖(γ u i).1‖ ≤ R) →
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u,
        cp_Dtot ζ ε U s w M σ σ' a 𝒞 X V (fun m e => Xd m e u) (fun m e => Vd m e u) u (γ u) i)
      volume 0 t ∧
    ∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members A entry u,
        cp_Dtot ζ ε U s w M σ σ' a 𝒞 X V (fun m e => Xd m e u) (fun m e => Vd m e u) u (γ u) i
      ≤ 2 * C * Λ * (M.card * A.card * s ^ 2 / U) := by
  obtain ⟨C, hC0, hCone⟩ := cp_one
  refine ⟨C, hC0, ?_⟩
  intro N ζ hζ ε U s w Vb Λ R L t A entry γ M σ σ' a 𝒞 X V Xd Vd J hγ hS ht0 hσ hVb hΛ1 hΛ hL
    hXc hderiv hsel hR
  obtain ⟨hε, hw, hwU, hU⟩ := hS.pos
  -- continuity of the positions and velocities of the particles on `[0, t]`
  have hxc' : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 t) := fun i u hu =>
    (hγ.position i (Finset.mem_univ i) u hu).continuousWithinAt
  have hxc : ∀ i ∈ A, ContinuousOn (fun u => (γ u i).1) (Icc 0 t) := fun i _ => hxc' i
  have hvc : ∀ i ∈ A, ContinuousOn (fun u => (γ u i).2) (Icc 0 t) := fun i hi u hu =>
    (hγ.velocity i (Finset.mem_univ i) u hu).continuousWithinAt
  -- bound of the acceleration of each particle on `[0, t]`
  have hbd : ∀ i ∈ A, ∃ Ai : ℝ, ∀ u ∈ Icc 0 t, ‖cp_acc ζ ε (γ u) i‖ ≤ Ai := by
    intro i hi
    have hsum : ContinuousOn (fun u => ∑ l ∈ Finset.univ.erase i,
        coreForce ζ ε ((γ u i).1 - (γ u l).1)) (Icc 0 t) := by
      refine continuousOn_finsetSum _ fun l hl => ?_
      have hxl : ContinuousOn (fun u => (γ u l).1) (Icc 0 t) := fun u hu =>
        (hγ.position l (Finset.mem_univ l) u hu).continuousWithinAt
      have hne : i ≠ l := fun h => (Finset.mem_erase.1 hl).1 h.symm
      intro u hu
      have hx : (γ u i).1 - (γ u l).1 ≠ 0 :=
        sub_ne_zero.2 (hγ.distinct u hu i (Finset.mem_univ i) l (Finset.mem_univ l) hne)
      have hf : ContinuousWithinAt (fun u => (γ u i).1 - (γ u l).1) (Icc 0 t) u :=
        ((hxc' i) u hu).sub (hxl u hu)
      exact ContinuousAt.comp_continuousWithinAt (f := fun u => (γ u i).1 - (γ u l).1)
        (coreForce_contAt hζ.smooth.continuousOn hε hx) hf
    have hc : ContinuousOn (fun u => cp_acc ζ ε (γ u) i) (Icc 0 t) := by
      unfold cp_acc
      exact hsum.const_smul (charge N)
    obtain ⟨Ci, hCi⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨Ci, hCi⟩
  choose! Ab hAb using hbd
  -- the one-slab bound for each pair (particle, slab)
  have hone : ∀ i ∈ A, ∀ m ∈ M,
      IntervalIntegrable (cp_piece ζ ε U s w M σ σ' a 𝒞 X V Xd Vd entry γ i m) volume 0 t ∧
      ∫ u in (0 : ℝ)..t, cp_piece ζ ε U s w M σ σ' a 𝒞 X V Xd Vd entry γ i m u
        ≤ 2 * C * Λ * s ^ 2 / U := by
    intro i hi m hm
    have hcone := hCone ε U s w Vb Λ R L (Ab i) t (entry i) m σ σ' a 𝒞 X V Xd Vd
      (fun u => (γ u i).1) (fun u => (γ u i).2) (fun u => cp_acc ζ ε (γ u) i) J
      (cp_Slabs_single hS hm) ht0 (hσ m hm).1 (hσ m hm).2 hVb hΛ1 hΛ hL
      (fun u hu => hR u hu i hi) (fun u hu => hAb i hi u hu)
      (fun e' he' => (hXc m hm e' he').1) (fun e' he' => (hXc m hm e' he').2)
      (hxc i hi) (hvc i hi)
      (fun u hu e' he' => (hsel u hu m hm e' he').2)
      (fun u hu huJ e' he' => (hderiv u hu huJ m hm e' he').1)
      (fun u hu huJ e' he' => (hderiv u hu huJ m hm e' he').2.1)
      (fun u hu huJ => (hγ.position i (Finset.mem_univ i) u (Ioo_subset_Icc_self hu)).hasDerivAt
        (Icc_mem_nhds hu.1 hu.2))
      (fun u hu huJ => by
        have h := (hγ.velocity i (Finset.mem_univ i) u (Ioo_subset_Icc_self hu)).hasDerivAt
          (Icc_mem_nhds hu.1 hu.2)
        simp only [add_zero] at h
        exact h)
      (fun u hu huJ e' he' => (hderiv u hu huJ m hm e' he').2.2.1)
      (fun u hu huJ e' he' => (hderiv u hu huJ m hm e' he').2.2.2)
      (fun u hu e' he' => (hsel u hu m hm e' he').1)
    exact hcone
  have hfun : (fun u => ∑ i ∈ Sparse.members A entry u,
        cp_Dtot ζ ε U s w M σ σ' a 𝒞 X V (fun m e => Xd m e u) (fun m e => Vd m e u) u (γ u) i)
      = fun u => ∑ i ∈ A, ∑ m ∈ M, cp_piece ζ ε U s w M σ σ' a 𝒞 X V Xd Vd entry γ i m u := by
    funext u
    rw [Sparse.members, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : entry i ≤ u
    · rw [if_pos h, cp_Dtot_split ζ hε hU.ne' M σ σ' a 𝒞 X V Xd Vd u (γ u) i]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [cp_piece, h, true_and]
    · rw [if_neg h]
      symm
      exact Finset.sum_eq_zero fun m _ => by simp [cp_piece, h]
  rw [hfun]
  refine ⟨cp_intSum A fun i hi => cp_intSum M fun m hm => (hone i hi m hm).1, ?_⟩
  rw [intervalIntegral.integral_finsetSum fun i hi =>
    cp_intSum M fun m hm => (hone i hi m hm).1]
  refine le_trans (Finset.sum_le_sum (g := fun _ => ∑ _m ∈ M, 2 * C * Λ * s ^ 2 / U)
    fun i hi => ?_) (le_of_eq ?_)
  · rw [intervalIntegral.integral_finsetSum fun m hm => (hone i hi m hm).1]
    exact Finset.sum_le_sum fun m hm => (hone i hi m hm).2
  · simp only [Finset.sum_const, nsmul_eq_mul]
    ring

end ChaosF.Proofs
