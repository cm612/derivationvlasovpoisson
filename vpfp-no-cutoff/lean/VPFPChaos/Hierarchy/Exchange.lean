module

public import VPFPChaos.Hierarchy.FrameShift

/-!
# Exchangeability of the particles

Relabelling of the particles of the regularised process: the sample law is invariant under permutations
that fix the first label, the process relabels pathwise (`frame_pathwise`), and the stop `ζ_1`, the clock
`A` and the discard set are invariant. Consequence: the external-particle term of the Dynkin margin does not
depend on which particle `j ≥ k` is used, and equals the particle-`k` term (for the `(k+1)`-particle measure).
-/

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Metric Set Filter
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Hierarchy

@[expose] public section

/-- Relabelling of the particles of a sample: `p = (u, w)` with `u = (z_0', B_0)` and noise `w`. -/
noncomputable def permS (N : ℕ) (π : Equiv.Perm (Fin N)) (p : Samp (UH N) N) : Samp (UH N) N :=
  ((fun i => p.1.1 (π i), p.1.2), fun i => p.2 (π i))

/-- Auxiliary lemma `permS_symm_comp` for the exchangeability argument. -/
theorem permS_symm_comp (N : ℕ) (π : Equiv.Perm (Fin N)) (p : Samp (UH N) N) :
    permS N π.symm (permS N π p) = p := by
  simp [permS]

/-- Auxiliary lemma `permS_comp_symm` for the exchangeability argument. -/
theorem permS_comp_symm (N : ℕ) (π : Equiv.Perm (Fin N)) (p : Samp (UH N) N) :
    permS N π (permS N π.symm p) = p := by
  simp [permS]

/-- Auxiliary lemma `measurable_permS` for the exchangeability argument. -/
theorem measurable_permS (N : ℕ) (π : Equiv.Perm (Fin N)) : Measurable (permS N π) := by
  unfold permS
  refine Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_
  · exact measurable_pi_iff.2 fun i => (measurable_pi_apply (π i)).comp (measurable_fst.comp measurable_fst)
  · exact measurable_snd.comp measurable_fst
  · exact measurable_pi_iff.2 fun i => (measurable_pi_apply (π i)).comp measurable_snd

/-- Relabelling as a measurable equivalence of the sample space. -/
noncomputable def permE (N : ℕ) (π : Equiv.Perm (Fin N)) : Samp (UH N) N ≃ᵐ Samp (UH N) N where
  toFun := permS N π
  invFun := permS N π.symm
  left_inv := fun p => permS_symm_comp N π p
  right_inv := fun p => permS_comp_symm N π p
  measurable_toFun := measurable_permS N π
  measurable_invFun := measurable_permS N π.symm

/-- Auxiliary lemma `permE_apply` for the exchangeability argument. -/
theorem permE_apply (N : ℕ) (π : Equiv.Perm (Fin N)) (p : Samp (UH N) N) :
    permE N π p = permS N π p := rfl

/-- The sample law `Pr ν W` is invariant under relabelling when `ν` is. -/
theorem Pr_permS_map (N : ℕ) {ν : Measure (UH N)} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    [IsProbabilityMeasure W] (π : Equiv.Perm (Fin N))
    (hν : ν.map (fun u : UH N => ((fun i => u.1 (π i)), u.2)) = ν) :
    (Pr ν W : Measure (Samp (UH N) N)).map (permS N π) = Pr ν W := by
  have hf : Measurable (fun u : UH N => ((fun i => u.1 (π i)), u.2)) :=
    (measurable_pi_iff.2 fun i => (measurable_pi_apply (π i)).comp measurable_fst).prodMk measurable_snd
  have hg : Measurable (fun w : Fin N → C(ℝ≥0, Pos) => fun i => w (π i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (π i)
  have hmap : (Pr ν W : Measure (Samp (UH N) N)).map (permS N π) =
      (ν.map (fun u : UH N => ((fun i => u.1 (π i)), u.2))).prod
        ((Measure.pi fun _ : Fin N => W).map (fun w : Fin N → C(ℝ≥0, Pos) => fun i => w (π i))) := by
    rw [Measure.map_prod_map_of_aemeasurable _ _ hf.aemeasurable hg.aemeasurable]
    rfl
  rw [hmap, hν]
  congr 1
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Fin N => C(ℝ≥0, Pos)) π.symm :
      (Fin N → C(ℝ≥0, Pos)) → (Fin N → C(ℝ≥0, Pos))) = fun w i => w (π i) := by
    funext w i
    have h := MeasurableEquiv.piCongrLeft_apply_apply π.symm (β := fun _ : Fin N => C(ℝ≥0, Pos)) w (π i)
    simpa using h
  rw [← e]
  exact Measure.pi_map_piCongrLeft π.symm (fun _ : Fin N => W)


/-- Auxiliary lemma `forceKt_perm` for the exchangeability argument. -/
theorem forceKt_perm (Kt : Pos → Pos) (N : ℕ) (z : Config N) (π : Equiv.Perm (Fin N)) (i : Fin N) :
    forceKt Kt N (fun j => z (π j)) i = forceKt Kt N z (π i) := by
  unfold forceKt
  congr 1
  refine Finset.sum_nbij' π π.symm ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at ha ⊢
    exact fun h => ha (π.injective h)
  · intro a ha
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at ha ⊢
    exact fun h => ha (by simpa using congrArg π h)
  · intro a _; simp
  · intro a _; simp
  · intro a _; simp


/-- `Uij` is symmetric. -/
theorem Uij_comm' (G : Geometry) (N : ℕ) (x y : Pos) : Uij G N x y = Uij G N y x := by
  unfold Uij; rw [rd_comm G x y]

/-- Twice the ordered-pair sum of `Wk` (`i < j`) is the sum over unordered pairs (`i ≠ j`). -/
theorem Wk_double (G : Geometry) (N : ℕ) (z : Config N) :
    2 * (∑ i, ∑ j, if i < j ∧ rd G (z i).1 (z j).1 ≤ Rr N then Uij G N (z i).1 (z j).1 else 0) =
      ∑ i, ∑ j, if i ≠ j ∧ rd G (z i).1 (z j).1 ≤ Rr N then Uij G N (z i).1 (z j).1 else 0 := by
  have hT : ∑ i, ∑ j, (if j < i ∧ rd G (z j).1 (z i).1 ≤ Rr N then Uij G N (z j).1 (z i).1 else 0)
      = ∑ i, ∑ j, if i < j ∧ rd G (z i).1 (z j).1 ≤ Rr N then Uij G N (z i).1 (z j).1 else 0 :=
    Finset.sum_comm
  have hpt : ∀ i j, (if i < j ∧ rd G (z i).1 (z j).1 ≤ Rr N then Uij G N (z i).1 (z j).1 else 0)
      + (if j < i ∧ rd G (z j).1 (z i).1 ≤ Rr N then Uij G N (z j).1 (z i).1 else 0)
      = (if i ≠ j ∧ rd G (z i).1 (z j).1 ≤ Rr N then Uij G N (z i).1 (z j).1 else 0) := by
    intro i j
    rw [rd_comm G (z j).1 (z i).1, Uij_comm' G N (z j).1 (z i).1]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp
    · simp [h, h.ne', not_lt.2 h.le]
  rw [two_mul]
  conv_lhs => arg 2; rw [← hT]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hpt i j

/-- The top-level killing functional is invariant under relabelling of the particles. -/
theorem Wk_perm_top (G : Geometry) (N : ℕ) (Cs : ℝ) (z : Config N) (π : Equiv.Perm (Fin N)) :
    Wk G N N Cs (fun j => z (π j)) = Wk G N N Cs z := by
  unfold Wk
  congr 1
  have h1 := Wk_double G N (fun j => z (π j))
  have h2 := Wk_double G N z
  have hT : ∑ i, ∑ j, (if i ≠ j ∧ rd G (z (π i)).1 (z (π j)).1 ≤ Rr N then
      Uij G N (z (π i)).1 (z (π j)).1 else 0)
      = ∑ i, ∑ j, if i ≠ j ∧ rd G (z i).1 (z j).1 ≤ Rr N then Uij G N (z i).1 (z j).1 else 0 := by
    set F : Fin N → Fin N → ℝ := fun a b =>
      if a ≠ b ∧ rd G (z a).1 (z b).1 ≤ Rr N then Uij G N (z a).1 (z b).1 else 0 with hF
    have key : ∀ i j, (if i ≠ j ∧ rd G (z (π i)).1 (z (π j)).1 ≤ Rr N then
        Uij G N (z (π i)).1 (z (π j)).1 else 0) = F (π i) (π j) := by
      intro i j
      simp only [hF, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
    have inner : ∀ i, ∑ j, F (π i) (π j) = ∑ j, F (π i) j := fun i => Equiv.sum_comp π (fun j => F (π i) j)
    simp only [inner]
    exact Equiv.sum_comp π (fun i => ∑ j, F i j)
  have hS : (∑ i, ∑ j, if i < j ∧ rd G (z (π i)).1 (z (π j)).1 ≤ Rr N then
      Uij G N (z (π i)).1 (z (π j)).1 else 0) = ∑ i, ∑ j, if i < j ∧ rd G (z i).1 (z j).1 ≤ Rr N then
      Uij G N (z i).1 (z j).1 else 0 := by
    linarith [h1, h2, hT]
  exact hS

/-- `Qi` is equivariant under relabelling. -/
theorem Qi_perm (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (π : Equiv.Perm (Fin N)) (i : Fin N) :
    Qi G N (fun j => z (π j)) i = Qi G N z (π i) := by
  unfold Qi
  congr 1
  exact Equiv.sum_comp π (fun j => Qf N (rd G (z (π i)).1 (z j).1))

/-- The good set is invariant under relabelling (one direction; the converse is obtained with `π⁻¹`). -/
theorem Good_of_perm (ε : ℝ) (G : Geometry) (N : ℕ) [NeZero N] (M A : ℝ) (B0 : Pos) (z : Config N)
    (π : Equiv.Perm (Fin N)) (h : Good ε G N M A B0 z) : Good ε G N M A B0 (fun j => z (π j)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i j hij => h1 (π i) (π j) (π.injective.ne hij), fun i => h2 (π i),
    fun i => ?_, fun i j j' hj hj' hjj' => h4 (π i) (π j) (π j') (fun e => hj (π.injective e))
      (fun e => hj' (π.injective e)) (fun e => hjj' (π.injective e))⟩
  rw [Qi_perm]
  exact h3 (π i)

/-- The good set is invariant under relabelling. -/
theorem Good_perm_iff (ε : ℝ) (G : Geometry) (N : ℕ) [NeZero N] (M A : ℝ) (B0 : Pos) (z : Config N)
    (π : Equiv.Perm (Fin N)) :
    Good ε G N M A B0 (fun j => z (π j)) ↔ Good ε G N M A B0 z := by
  refine ⟨fun h => ?_, Good_of_perm ε G N M A B0 z π⟩
  have h2 := Good_of_perm ε G N M A B0 _ π.symm h
  simpa using h2

/-- The initial discard is invariant under relabelling. -/
theorem Disc_perm_iff (G : Geometry) (N : ℕ) [NeZero N] (A0 : ℝ) (z : Config N) (π : Equiv.Perm (Fin N)) :
    Disc G N A0 (fun j => z (π j)) ↔ Disc G N A0 z := by
  unfold Disc
  simp only [Qi_perm]
  constructor
  · rintro (⟨i, h⟩ | ⟨i, j, hij, h⟩)
    · exact Or.inl ⟨π i, h⟩
    · exact Or.inr ⟨π i, π j, fun e => hij (π.injective e), h⟩
  · rintro (⟨i, h⟩ | ⟨i, j, hij, h⟩)
    · exact Or.inl ⟨π.symm i, by simpa using h⟩
    · exact Or.inr ⟨π.symm i, π.symm j, fun e => hij (by simpa using congrArg π e), by simpa using h⟩


/-- Equivariance of the regularised process, almost surely and for all times: relabelling the sample
relabels the process (pathwise uniqueness, `frame_pathwise`). -/
theorem Zr_permS_ae (I : Interaction) {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) {N : ℕ}
    {ν : Measure (UH N)} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W]
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    (π : Equiv.Perm (Fin N)) (hν : ν.map (fun u : UH N => ((fun i => u.1 (π i)), u.2)) = ν) :
    ∀ᵐ p ∂(Pr ν W), ∀ t : ℝ≥0, Zr t (permS N π p) = fun i => Zr t p (π i) := by
  obtain ⟨L, hL⟩ := forceKt_lipschitz hK N
  have hmp : MeasurePreserving (permS N π) (Pr ν W) (Pr ν W) :=
    ⟨measurable_permS N π, Pr_permS_map N π hν⟩
  filter_upwards [hZ.position, hZ.velocity, hmp.quasiMeasurePreserving.ae hZ.position,
    hmp.quasiMeasurePreserving.ae hZ.velocity] with p hp0 hv0 hp1 hv1
  have hA : Continuous (fun t => Zr t (permS N π p)) := hZ.cont _
  have hB : Continuous (fun t : ℝ≥0 => fun i => Zr t p (π i)) :=
    continuous_pi fun i => (continuous_apply (π i)).comp (hZ.cont p)
  have hstart : ∀ i, Zr 0 (permS N π p) i = Zr 0 p (π i) := by
    intro i
    simp only [hZ.start]
    rfl
  have hcq : ∀ i, Continuous fun u : ℝ => Zr u.toNNReal (permS N π p) i := fun i =>
    (continuous_apply i).comp ((hZ.cont _).comp continuous_real_toNNReal)
  have hcp : ∀ i, Continuous fun u : ℝ => Zr u.toNNReal p (π i) := fun i =>
    (continuous_apply (π i)).comp ((hZ.cont p).comp continuous_real_toNNReal)
  have hpos : ∀ (t : ℝ≥0) (i : Fin N), (Zr t (permS N π p) i).1 - (Zr t p (π i)).1 =
      ∫ u in (0 : ℝ)..(t : ℝ), ((Zr u.toNNReal (permS N π p) i).2 - (Zr u.toNNReal p (π i)).2) := by
    intro t i
    have e1 : (Zr t (permS N π p) i).1 = (Zr 0 p (π i)).1 +
        ∫ u in (0 : ℝ)..(t : ℝ), (Zr u.toNNReal (permS N π p) i).2 := by
      have := hp1 t i
      rw [hstart i] at this
      exact this
    have e2 : (Zr t p (π i)).1 = (Zr 0 p (π i)).1 +
        ∫ u in (0 : ℝ)..(t : ℝ), (Zr u.toNNReal p (π i)).2 := hp0 t (π i)
    have h1 : IntervalIntegrable (fun u : ℝ => (Zr u.toNNReal (permS N π p) i).2) MeasureTheory.volume 0 (t : ℝ) :=
      (continuous_snd.comp (hcq i)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun u : ℝ => (Zr u.toNNReal p (π i)).2) MeasureTheory.volume 0 (t : ℝ) :=
      (continuous_snd.comp (hcp i)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2, e1, e2]
    abel
  have hvel : ∀ (t : ℝ≥0) (i : Fin N), (Zr t (permS N π p) i).2 - (Zr t p (π i)).2 =
      ∫ u in (0 : ℝ)..(t : ℝ), (forceKt Kt N (Zr u.toNNReal (permS N π p)) i
        - forceKt Kt N (fun j => Zr u.toNNReal p (π j)) i) := by
    intro t i
    have hBp : ∀ u : ℝ, forceKt Kt N (fun j => Zr u.toNNReal p (π j)) i =
        forceKt Kt N (Zr u.toNNReal p) (π i) := fun u => forceKt_perm Kt N (Zr u.toNNReal p) π i
    simp only [hBp]
    have hf1 : Continuous fun u : ℝ => forceKt Kt N (Zr u.toNNReal (permS N π p)) i :=
      (continuous_apply i).comp (hL.continuous.comp ((hZ.cont _).comp continuous_real_toNNReal))
    have hf0 : Continuous fun u : ℝ => forceKt Kt N (Zr u.toNNReal p) (π i) :=
      (continuous_apply (π i)).comp (hL.continuous.comp ((hZ.cont p).comp continuous_real_toNNReal))
    have e1 : (Zr t (permS N π p) i).2 = (Zr 0 p (π i)).2 +
        (∫ u in (0 : ℝ)..(t : ℝ), forceKt Kt N (Zr u.toNNReal (permS N π p)) i) +
        Real.sqrt (2 * I.σ) • (p.2 (π i) t - p.2 (π i) 0) := by
      have := hv1 t i
      rw [hstart i] at this
      exact this
    have e2 : (Zr t p (π i)).2 = (Zr 0 p (π i)).2 +
        (∫ u in (0 : ℝ)..(t : ℝ), forceKt Kt N (Zr u.toNNReal p) (π i)) +
        Real.sqrt (2 * I.σ) • (p.2 (π i) t - p.2 (π i) 0) := hv0 t (π i)
    rw [intervalIntegral.integral_sub (hf1.intervalIntegrable _ _) (hf0.intervalIntegrable _ _),
      e1, e2]
    abel
  refine fun t => frame_pathwise hL hA hB (fun t i => hpos t i) (fun t i => hvel t i) t


/-- The stop `ζ_1` is invariant under relabelling (the process relabels, the mark and the initial discard
are invariant). -/
theorem zeta1_permS_eq (N : ℕ) [NeZero N] (ε A0 A M : ℝ) (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    (π : Equiv.Perm (Fin N)) (p : Samp (UH N) N)
    (heq : ∀ t : ℝ≥0, Zr t (permS N π p) = fun i => Zr t p (π i)) :
    zeta1 N ε A0 A M G Zr (permS N π p) = zeta1 N ε A0 A M G Zr p := by
  have hB : (permS N π p).1.2 = p.1.2 := rfl
  unfold zeta1
  simp only [hB, heq, Disc_perm_iff, Good_perm_iff]

/-- The clock integral is invariant under relabelling. -/
theorem Aint_permS_eq (N : ℕ) [NeZero N] (ε A0 A M Cs : ℝ) (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    (π : Equiv.Perm (Fin N)) (p : Samp (UH N) N)
    (heq : ∀ t : ℝ≥0, Zr t (permS N π p) = fun i => Zr t p (π i)) (t : ℝ≥0) :
    Aint N ε A0 A M Cs G Zr t (permS N π p) = Aint N ε A0 A M Cs G Zr t p := by
  have hz := zeta1_permS_eq N ε A0 A M G Zr π p heq
  have hc : ∀ u : ℝ≥0, cW N Cs G Zr u (permS N π p) = cW N Cs G Zr u p := by
    intro u
    unfold cW
    rw [heq u, Wk_perm_top]
  unfold Aint
  congr 1
  funext u
  rw [hz, hc]

/-- The integrand `1_{t<ζ_1} e^{-A_t} G(Z_{1..k}, Z_j)` of the external-particle term, as a function of the
sample (`Z_j` is the position-velocity of particle `j` frozen at `ζ_1`). -/
noncomputable def exchIntegrand (I : Interaction) (N : ℕ) (ε A0 A M Cs : ℝ)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) {k : ℕ} (hk : k ≤ N) (G : (Fin k → Phase) → Phase → ℝ)
    (t : ℝ≥0) (j : Fin N) (p : Samp (UH N) N) : ℝ :=
  if (t : ℝ≥0∞) < zeta1 N ε A0 A M I.geom Zr p then
    Real.exp (-Aint N ε A0 A M Cs I.geom Zr t p) *
      G (Zk N ε A0 A M I.geom Zr hk t p) (Zr (stopT (zeta1 N ε A0 A M I.geom Zr p) t) p j)
  else 0

/-- **Exchangeability of the external particles.** For `1 ≤ k < N` and a particle `j ≥ k` (0-based), the
integral of `exchIntegrand` over the sample law does not depend on `j`: the transposition of `j` and `k`
fixes the first label (`hsym`), preserves `Pr ν W` (`Pr_permS_map`) and maps the integrand for `j` to the
integrand for `k` almost surely (`Zr_permS_ae`, `zeta1_permS_eq`, `Aint_permS_eq`). -/
theorem integral_exch_swap (I : Interaction) {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) {N : ℕ}
    {ν : Measure (UH N)} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W]
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    (hsym : ∀ π : Equiv.Perm (Fin N), (∀ i : Fin N, i.val = 0 → π i = i) →
      ν.map (fun u : UH N => ((fun i => u.1 (π i)), u.2)) = ν)
    (ε A0 A M Cs : ℝ) {k : ℕ} (hkN : k < N) (hk1 : 1 ≤ k) (j : Fin N) (hj : k ≤ j.val)
    (G : (Fin k → Phase) → Phase → ℝ) (t : ℝ≥0) :
    ∫ p, exchIntegrand I N ε A0 A M Cs Zr hkN.le G t j p ∂(Pr ν W)
      = ∫ p, exchIntegrand I N ε A0 A M Cs Zr hkN.le G t ⟨k, hkN⟩ p ∂(Pr ν W) := by
  have : NeZero N := ⟨by omega⟩
  set kk : Fin N := ⟨k, hkN⟩ with hkk
  set τ : Equiv.Perm (Fin N) := Equiv.swap j kk with hτdef
  have hτ0 : ∀ i : Fin N, i.val = 0 → τ i = i := by
    intro i hi
    have hij : i ≠ j := by
      intro h; rw [h] at hi; omega
    have hik : i ≠ kk := by
      intro h; have := congrArg Fin.val h; simp only [hkk] at this; omega
    exact Equiv.swap_apply_of_ne_of_ne hij hik
  have hτfix : ∀ i : Fin k, τ (Fin.castLE hkN.le i) = Fin.castLE hkN.le i := by
    intro i
    have hij : Fin.castLE hkN.le i ≠ j := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_castLE] at this; omega
    have hik : Fin.castLE hkN.le i ≠ kk := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_castLE, hkk] at this; omega
    exact Equiv.swap_apply_of_ne_of_ne hij hik
  have hτj : τ j = kk := Equiv.swap_apply_left j kk
  have hmp : MeasurePreserving (permE N τ) (Pr ν W) (Pr ν W) :=
    ⟨measurable_permS N τ, Pr_permS_map N τ (hsym τ hτ0)⟩
  have heq := Zr_permS_ae I hK hZ τ (hsym τ hτ0)
  have hpt : ∀ p : Samp (UH N) N, (∀ s : ℝ≥0, Zr s (permS N τ p) = fun i => Zr s p (τ i)) →
      exchIntegrand I N ε A0 A M Cs Zr hkN.le G t j (permS N τ p)
        = exchIntegrand I N ε A0 A M Cs Zr hkN.le G t kk p := by
    intro p hp
    have hz : zeta1 N ε A0 A M I.geom Zr (permS N τ p) = zeta1 N ε A0 A M I.geom Zr p :=
      zeta1_permS_eq N ε A0 A M I.geom Zr τ p hp
    have hZk : Zk N ε A0 A M I.geom Zr hkN.le t (permS N τ p) = Zk N ε A0 A M I.geom Zr hkN.le t p := by
      funext i
      simp only [Zk, hz, hp, hτfix]
    unfold exchIntegrand
    simp only [hz, Aint_permS_eq N ε A0 A M Cs I.geom Zr τ p hp, hZk, hp, hτj]
  calc ∫ p, exchIntegrand I N ε A0 A M Cs Zr hkN.le G t j p ∂(Pr ν W)
      = ∫ p, exchIntegrand I N ε A0 A M Cs Zr hkN.le G t j (permS N τ p) ∂(Pr ν W) :=
        (hmp.integral_comp' (exchIntegrand I N ε A0 A M Cs Zr hkN.le G t j)).symm
    _ = ∫ p, exchIntegrand I N ε A0 A M Cs Zr hkN.le G t kk p ∂(Pr ν W) := by
        refine integral_congr_ae ?_
        filter_upwards [heq] with p hp using hpt p hp


/-- The `k+1`-particle survival measure integrates the function of the first `k` particles and particle `k`
as the integrand `exchIntegrand` with the particle `k` (the last label of `Fin (k+1)`). -/
theorem integral_muK_succ_eq (I : Interaction) {Kt : Pos → Pos} {N : ℕ} (hN : 2 ≤ N)
    (hK : RegKernel I (rStarE N I.ε / 2) Kt) {ν : Measure (UH N)} [IsFiniteMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    (A0 A M Cs : ℝ) (hM0 : 0 ≤ M) {k : ℕ} (hkN : k < N)
    (G : (Fin k → Phase) → Phase → ℝ) (hG : Measurable fun q : (Fin k → Phase) × Phase => G q.1 q.2)
    {B : ℝ} (hGB : ∀ z y, |G z y| ≤ B) (t : ℝ≥0) :
    ∫ zyu, G (fun i => zyu (Fin.castSucc i)) (zyu (Fin.last k))
        ∂(muK N I.ε A0 A M Cs I.geom ν W Zr (Nat.succ_le_of_lt hkN) t)
      = ∫ p, exchIntegrand I N I.ε A0 A M Cs Zr hkN.le G t ⟨k, hkN⟩ p ∂(Pr ν W) := by
  obtain ⟨C1, hS1⟩ := stoppedSys_Zk N I hN I.ε A0 A M hK hW hZ (Nat.succ_le_of_lt hkN) hM0
  have hZt : Measurable (Zk N I.ε A0 A M I.geom Zr (Nat.succ_le_of_lt hkN) t) :=
    ((hS1.adapted t).mono (filt_le t) le_rfl)
  have hζm : Measurable (zeta1 N I.ε A0 A M I.geom Zr) := measurable_zeta hS1
  have hstop := isStopTime_zeta1 N I.ε A0 A M I.geom Zr hZ.cont hZ.adapted
  have hAt : Measurable (Aint N I.ε A0 A M Cs I.geom Zr t) :=
    ((Aint_adapted N I.ε A0 A M Cs I.geom Zr hZ.cont hZ.adapted hstop t).mono (filt_le t) le_rfl)
  have hpair : Measurable fun zyu : Fin (k + 1) → Phase =>
      ((fun i => zyu (Fin.castSucc i)), zyu (Fin.last k)) :=
    (measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castSucc i)).prodMk
      (measurable_pi_apply (Fin.last k))
  have hf : Measurable fun zyu : Fin (k + 1) → Phase => G (fun i => zyu (Fin.castSucc i)) (zyu (Fin.last k)) :=
    hG.comp hpair
  unfold muK
  rw [integral_survMeasure t hZt hζm hAt hf (B := B) (fun z => hGB _ _)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [exchIntegrand]
  rfl

end

end VPFPChaos.Hierarchy
