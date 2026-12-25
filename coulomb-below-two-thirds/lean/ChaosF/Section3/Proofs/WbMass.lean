module

public import ChaosF.Section3.Proofs.WbDefs
public import ChaosF.Section3.Proofs.WbWin
public import ChaosF.Section3.Proofs.WbSplit2
public import ChaosF.Section3.Proofs.WbMass3

/-! # Part F, Section 3: the removed values of the majorant (FILE WbMass, prefix `wb_`)

Plan (`wb_massStmt`): for a label `α` and a particle `l` in the growing set, the weight
`wb_val α u (γ u l)` is transported freely (`∂_u + v·∇_x` kills its spatial factor), so along the
trajectory it changes only by the velocity derivative times the acceleration.  Positivity and
`∑_α wb_val ≤ B` bound the values at the entry times, the accelerations split into an exterior part
(`Work.acc` outside the growing set, paid by `exteriorB`) and an internal part, whose contribution is
the integrand of `ZB(∇ bumps)` by oddness of `coreForce`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Filter Topology
open ChaosF ChaosF.Work
open Classical

/-- The fundamental theorem of calculus along one trajectory: the free transport identity. -/
theorem wb_val_ftc {N : ℕ} {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
    {γ : ℝ → Config N} {tf : ℝ} (hζ : Cutoff ζ) (hd : Work.Data ζ P Δ C₀ D A entry γ tf)
    {n : ℕ} (ℓ V : ℝ) (c : Fin n → Phase) (t : Fin n → ℝ) (spatial : Prop)
    (α : Fin n) (l : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ tf) :
    wb_val wb_beta ℓ V c spatial α b (γ b l) - wb_val wb_beta ℓ V c spatial α a (γ a l) =
      ∫ u in a..b, fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V c spatial α u ((γ u l).1, w)) (γ u l).2
        (wb_acc ζ P.ε (charge N) γ u l) := by
  have hsys := hd.system
  have hT : 0 ≤ tf := hd.horizon.1
  have hε : 0 < P.ε := hd.pos.2.1
  have hG := wb_G_cd ℓ V c spatial α
  have hz : ContinuousOn (fun u : ℝ => ((u, ((γ u l).1, (γ u l).2)) : ℝ × Phase)) (Icc 0 tf) :=
    continuousOn_id.prodMk ((wb_hx hsys l).prodMk (wb_hv hsys l))
  have hc0 := ContinuousOn.comp (g := fun p : ℝ × Phase => wb_val wb_beta ℓ V c spatial α p.1 p.2)
    (f := fun u : ℝ => ((u, ((γ u l).1, (γ u l).2)) : ℝ × Phase)) hG.continuous.continuousOn hz
    (fun u _ => mem_univ _)
  have hc : ContinuousOn (fun u => wb_val wb_beta ℓ V c spatial α u (γ u l)) (Icc 0 tf) := hc0
  have hd' : ∀ u ∈ Ioo 0 tf, HasDerivAt (fun u => wb_val wb_beta ℓ V c spatial α u (γ u l))
      (fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V c spatial α u ((γ u l).1, w)) (γ u l).2
        (wb_acc ζ P.ε (charge N) γ u l)) u :=
    fun u hu => wb_phi_deriv hsys ℓ V c spatial α l hG hu
  have hi := wb_phi_int hζ.smooth.continuousOn hε hT hsys ℓ V c spatial α l hG
  exact (wb_ftc hc hd' hi ha hab hb).symm

/-- The oddness of the core force: the internal work is the signed pair sum. -/
theorem wb_odd_pairs {N : ℕ} (B : Finset (Fin N)) (F : Fin N → Fin N → Pos) (G : Fin N → Pos)
    (hF : ∀ i j, F j i = -F i j) :
    ∑ i ∈ B, ∑ j ∈ B.erase i, inner ℝ (F i j) (G i) =
      ∑ i ∈ B, ∑ l ∈ B.filter (fun l => i < l), inner ℝ (F i l) (G i - G l) := by
  rw [wb_pair_sum B (fun i j => inner ℝ (F i j) (G i))]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [hF i l, inner_sub_right, inner_neg_left]
  ring

/-- The internal and external parts of the balance on the current set, pointwise in time. -/
lemma wb_I_split {N n : ℕ} (ζ : ℝ → ℝ) (ε ℓ V : ℝ) (cc : Fin n → Phase) (spatial : Prop)
    (t : Fin n → ℝ) (γ : ℝ → Config N) (B : Finset (Fin N)) (u : ℝ) :
    ∑ i ∈ B, Work.Ag (bumps wb_beta ℓ V cc t spatial) u (γ u i).1 (γ u i).2 (wb_acc ζ ε (charge N) γ u i) =
      (∑ i ∈ B, ∑ l ∈ B.filter (fun l => i < l), inner ℝ (charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1))
        (wb_grad (bumps wb_beta ℓ V cc t spatial) u (γ u i) - wb_grad (bumps wb_beta ℓ V cc t spatial) u (γ u l))) +
      ∑ i ∈ B, Work.Ag (bumps wb_beta ℓ V cc t spatial) u (γ u i).1 (γ u i).2 (Work.acc ζ ε B (γ u) i) := by
  have h := wb_b2 ζ ε (bumps wb_beta ℓ V cc t spatial u) B (γ u) (charge N)
  have e1 : ∀ (A B : Pos →L[ℝ] ℝ) (x : Pos), (A - B) x = A x - B x := fun A B x => rfl
  simp only [Work.Ag, wb_acc, Work.acc]
  rw [h]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [inner_sub_right, wb_inner_grad, wb_inner_grad]
  unfold Work.Ag
  simp only [e1]
  abel

/-- The removed values of the majorant (`wb_massStmt`): free transport, positivity, the sum bound
`∑ α wb_val ≤ B`, the velocity bound of the bumps and `exteriorB`. -/
theorem wb_mass : wb_massStmt := by
  intro N ζ P Δ C₀ D A entry γ tf hζ hd ℓ V B Cb spatial hℓ hV hB hCb n c t ht hsum hgrad
  have hsys := hd.system
  have hT : 0 ≤ tf := hd.horizon.1
  have hε : 0 < P.ε := hd.pos.2.1
  have hζc : ContinuousOn ζ (Ici 0) := hζ.smooth.continuousOn
  have hG : ∀ α, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => wb_val wb_beta ℓ V c spatial α p.1 p.2) :=
    fun α => wb_G_cd ℓ V c spatial α
  have hcont : ∀ l α, ContinuousOn (fun u => wb_val wb_beta ℓ V c spatial α u (γ u l)) (Icc 0 tf) := by
    intro l α
    have hz : ContinuousOn (fun u : ℝ => ((u, ((γ u l).1, (γ u l).2)) : ℝ × Phase)) (Icc 0 tf) :=
      continuousOn_id.prodMk ((wb_hx hsys l).prodMk (wb_hv hsys l))
    have hc0 := ContinuousOn.comp (g := fun p : ℝ × Phase => wb_val wb_beta ℓ V c spatial α p.1 p.2)
      (f := fun u : ℝ => ((u, ((γ u l).1, (γ u l).2)) : ℝ × Phase)) (hG α).continuous.continuousOn hz
      (fun u _ => mem_univ _)
    exact hc0
  -- the telescoping identity over the pairs (label, α)
  have hb1 := wb_b1 A (Finset.univ : Finset (Fin n)) tf (fun l => max (entry l) 0) t
    (fun l α u => wb_val wb_beta ℓ V c spatial α u (γ u l))
    (fun l α u => fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V c spatial α u ((γ u l).1, w)) (γ u l).2
      (wb_acc ζ P.ε (charge N) γ u l))
    (fun l _ α _ => hcont l α)
    (fun l _ α _ u hu => wb_phi_deriv hsys ℓ V c spatial α l (hG α) hu)
    (fun l _ α _ => wb_phi_int hζc hε hT hsys ℓ V c spatial α l (hG α))
    (fun l _ => le_max_right _ _) (fun α _ => ht α)
  beta_reduce at hb1
  have hJ0 := wb_b1_int A (Finset.univ : Finset (Fin n)) tf (fun l => max (entry l) 0) t
    (fun l α u => fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V c spatial α u ((γ u l).1, w)) (γ u l).2
      (wb_acc ζ P.ε (charge N) γ u l))
    (fun l _ α _ => wb_phi_int hζc hε hT hsys ℓ V c spatial α l (hG α)) (fun l _ => le_max_right _ _)
  beta_reduce at hJ0
  have hJ := hJ0
  have hX := wb_X_int (ℓ := ℓ) (V := V) hζc hε hT hsys c spatial t A entry
  have hS := wb_S_int hζc hε hT hsys A entry
  -- the active sum at each time splits into the internal and the external part
  have hI : ∀ u, ∑ i ∈ Sparse.members A entry u, Work.Ag (bumps wb_beta ℓ V c t spatial) u (γ u i).1 (γ u i).2
      (wb_acc ζ P.ε (charge N) γ u i) =
      (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
        inner ℝ (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))
          (wb_grad (bumps wb_beta ℓ V c t spatial) u (γ u i) - wb_grad (bumps wb_beta ℓ V c t spatial) u (γ u l))) +
      ∑ i ∈ Sparse.members A entry u, Work.Ag (bumps wb_beta ℓ V c t spatial) u (γ u i).1 (γ u i).2
        (Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i) :=
    fun u => wb_I_split ζ P.ε ℓ V c spatial t γ (Sparse.members A entry u) u
  -- the integrand of the telescoping identity is the active sum of the accelerations
  have hJI : ∀ u ∈ Icc 0 tf, ∑ i ∈ A.filter (fun i => max (entry i) 0 ≤ u),
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => u < t j),
        fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V c spatial j u ((γ u i).1, w)) (γ u i).2
          (wb_acc ζ P.ε (charge N) γ u i) =
      ∑ i ∈ Sparse.members A entry u, Work.Ag (bumps wb_beta ℓ V c t spatial) u (γ u i).1 (γ u i).2
        (wb_acc ζ P.ε (charge N) γ u i) := by
    intro u hu
    have hf : A.filter (fun i => max (entry i) 0 ≤ u) = Sparse.members A entry u := by
      ext i
      simp [Sparse.members, max_le_iff, hu.1]
    rw [hf]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [wb_bumps_Ag]
  -- the telescoping integral
  have hJint : ∫ u in (0 : ℝ)..tf, ∑ i ∈ A.filter (fun i => max (entry i) 0 ≤ u),
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => u < t j),
        fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V c spatial j u ((γ u i).1, w)) (γ u i).2
          (wb_acc ζ P.ε (charge N) γ u i) =
      ∫ u in (0 : ℝ)..tf, ∑ i ∈ Sparse.members A entry u, Work.Ag (bumps wb_beta ℓ V c t spatial) u (γ u i).1
        (γ u i).2 (wb_acc ζ P.ε (charge N) γ u i) := by
    refine intervalIntegral.integral_congr (fun u hu => hJI u ?_)
    rw [Set.uIcc_of_le hT] at hu
    exact hu
  -- values at the entry times
  have hsplit : ∀ α, ∑ l ∈ Sparse.members A entry (t α), wb_val wb_beta ℓ V c spatial α (t α) (γ (t α) l) =
      ∑ l ∈ Sparse.members A entry (t α), wb_val wb_beta ℓ V c spatial α (max (entry l) 0) (γ (max (entry l) 0) l) +
      ∑ l ∈ A.filter (fun l => max (entry l) 0 ≤ t α), (wb_val wb_beta ℓ V c spatial α (t α) (γ (t α) l) -
        wb_val wb_beta ℓ V c spatial α (max (entry l) 0) (γ (max (entry l) 0) l)) := by
    intro α
    have hf : A.filter (fun l => max (entry l) 0 ≤ t α) = Sparse.members A entry (t α) := by
      ext l
      simp [Sparse.members, max_le_iff, (ht α).1]
    rw [hf, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  have hL : ∑ α, ∑ l ∈ Sparse.members A entry (t α), wb_val wb_beta ℓ V c spatial α (t α) (γ (t α) l) =
      ∑ α, ∑ l ∈ Sparse.members A entry (t α), wb_val wb_beta ℓ V c spatial α (max (entry l) 0) (γ (max (entry l) 0) l) +
      ∫ u in (0 : ℝ)..tf, ∑ i ∈ A.filter (fun i => max (entry i) 0 ≤ u),
        ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => u < t j),
          fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V c spatial j u ((γ u i).1, w)) (γ u i).2
            (wb_acc ζ P.ε (charge N) γ u i) := by
    rw [← hb1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun α _ => hsplit α)
  have hP1 : ∑ α, ∑ l ∈ Sparse.members A entry (t α), wb_val wb_beta ℓ V c spatial α (max (entry l) 0) (γ (max (entry l) 0) l)
      ≤ B * (A.card : ℝ) := by
    calc _ ≤ ∑ α, ∑ l ∈ A, wb_val wb_beta ℓ V c spatial α (max (entry l) 0) (γ (max (entry l) 0) l) :=
          Finset.sum_le_sum (fun α _ => Finset.sum_le_sum_of_subset_of_nonneg
            (fun l hl => (Finset.mem_filter.1 hl).1) (fun l _ _ => wb_val_nonneg' ℓ V c spatial α _ _))
      _ = ∑ l ∈ A, ∑ α, wb_val wb_beta ℓ V c spatial α (max (entry l) 0) (γ (max (entry l) 0) l) :=
          Finset.sum_comm
      _ ≤ ∑ l ∈ A, B := Finset.sum_le_sum (fun l _ => hsum _ _)
      _ = B * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- the external part of the work
  have hXb : ∫ u in (0 : ℝ)..tf, ∑ i ∈ Sparse.members A entry u, Work.Ag (bumps wb_beta ℓ V c t spatial) u
      (γ u i).1 (γ u i).2 (Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i) ≤ Cb / V * B * (C₀ * P.k * P.U) := by
    calc _ ≤ ∫ u in (0 : ℝ)..tf, Cb / V * B * ∑ i ∈ Sparse.members A entry u,
          ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖ :=
          intervalIntegral.integral_mono_on hT hX (hS.const_mul (Cb / V * B))
            (fun u hu => wb_X_bound ℓ V B Cb tf c t spatial hV hCb hB hsum hgrad A entry hu)
      _ = Cb / V * B * ∫ u in (0 : ℝ)..tf, ∑ i ∈ Sparse.members A entry u,
          ‖Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ Cb / V * B * (C₀ * P.k * P.U) :=
          mul_le_mul_of_nonneg_left hd.exteriorB (mul_nonneg (div_nonneg hCb hV.le) hB)
  -- the internal part is the integrand of `ZB`
  have hYint : ∫ u in (0 : ℝ)..tf, (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
        inner ℝ (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))
          (wb_grad (bumps wb_beta ℓ V c t spatial) u (γ u i) - wb_grad (bumps wb_beta ℓ V c t spatial) u (γ u l))) =
      (∫ u in (0 : ℝ)..tf, ∑ i ∈ A.filter (fun i => max (entry i) 0 ≤ u),
        ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => u < t j),
          fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V c spatial j u ((γ u i).1, w)) (γ u i).2
            (wb_acc ζ P.ε (charge N) γ u i)) -
      ∫ u in (0 : ℝ)..tf, ∑ i ∈ Sparse.members A entry u, Work.Ag (bumps wb_beta ℓ V c t spatial) u
        (γ u i).1 (γ u i).2 (Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i) := by
    rw [← intervalIntegral.integral_sub hJ hX]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le hT] at hu
    have h1 := hJI u hu
    have h2 := hI u
    linarith
  have hZB : ZB ζ P A entry γ tf (wb_grad (bumps wb_beta ℓ V c t spatial)) =
      ∫ u in (0 : ℝ)..tf, (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
        inner ℝ (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))
          (wb_grad (bumps wb_beta ℓ V c t spatial) u (γ u i) - wb_grad (bumps wb_beta ℓ V c t spatial) u (γ u l))) :=
    rfl
  have hK : Cb * B / V * (C₀ * P.k * P.U) = Cb / V * B * (C₀ * P.k * P.U) := by ring
  rw [hL, hZB]
  linarith [hP1, hYint, hXb, hK]

end ChaosF.Proofs
