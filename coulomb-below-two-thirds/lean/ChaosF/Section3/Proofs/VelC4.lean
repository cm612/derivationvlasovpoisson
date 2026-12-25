module

public import ChaosF.Section3.Proofs.VelC3

/-! # Part F, Section 3: velocity centres, the internal and external parts of the balance (FILE VelC4, prefix `vlc_`)

Algebraic identities used in the counting argument:
* `vlc_inner_grad`: the inner product with a gradient is the derivative;
* `vlc_zb_sum`: the internal part `∑_i ∑_{j} ⟨∇Φ(v_i), F_ij⟩` is the pair form of `Work.ZB`;
* `vlc_split_sum`: the velocity force of a label splits into the part from the set `M` and the part from its complement;
* `vlc_ite_int`: an indicator of a measurable set times a function continuous on `[0,t]` is interval integrable. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- An indicator of a measurable set times a function continuous on `[0, t]`, written with `if`. -/
lemma vlc_ite_int {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ} {P : Set ℝ} (hP : MeasurableSet P)
    (hg : ContinuousOn g (Icc 0 t)) :
    IntervalIntegrable (fun u => if u ∈ P then g u else 0) volume 0 t := by
  have h := vlc_ind_int hP ht hg
  convert h using 1
  funext u
  simp [Set.indicator_apply]

/-- The inner product with a gradient is the derivative. -/
lemma vlc_inner_grad {Φ : Pos → ℝ} (x w : Pos) : inner ℝ w (gradient Φ x) = fderiv ℝ Φ x w := by
  rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- The coulomb force is odd. -/
lemma vlc_coreForce_neg (ζ : ℝ → ℝ) (ε : ℝ) (x : Pos) : coreForce ζ ε (-x) = -coreForce ζ ε x := by
  unfold coreForce
  by_cases hx : x = 0
  · subst hx; simp
  · have hx' : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [if_neg hx, if_neg hx', norm_neg, smul_neg]
    rw [smul_neg]

/-- The coulomb force vanishes on the diagonal. -/
lemma vlc_coreForce_zero (ζ : ℝ → ℝ) (ε : ℝ) : coreForce ζ ε 0 = 0 := by
  simp [coreForce]

/-- A double sum of the derivative of `Φ` at `v_i` applied to the forces `F_ij`, odd in `(i,j)`, is the pair form of the
internal work with the gradients of `Φ`. -/
lemma vlc_zb_sum {ι : Type*} [LinearOrder ι] (S : Finset ι) (Φ : Pos → ℝ) (v : ι → Pos) (F : ι → ι → Pos)
    (hF : ∀ i j, F j i = -F i j) (hF0 : ∀ i, F i i = 0) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), inner ℝ (F i j) (gradient Φ (v i) - gradient Φ (v j)) =
      ∑ i ∈ S, ∑ j ∈ S, fderiv ℝ Φ (v i) (F i j) := by
  set K : ι → ι → ℝ := fun i j => fderiv ℝ Φ (v i) (F i j) with hKdef
  have hd : ∀ i, K i i = 0 := by intro i; simp [hKdef, hF0]
  rw [vlc_sum_pairs S K hd]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hKji : K j i = -(fderiv ℝ Φ (v j)) (F i j) := by
    simp only [hKdef]; rw [hF i j, map_neg]
  rw [inner_sub_right, vlc_inner_grad, vlc_inner_grad, hKji]
  simp only [hKdef]
  ring

/-- The velocity force of a label `i` of the full system splits into the part from the set `M` and the part from
its complement (the labels outside `M`, other than `i`). -/
lemma vlc_split_sum (M : Finset (Fin N)) (i : Fin N) (f : Fin N → Pos) :
    ∑ j ∈ Finset.univ.erase i, f j = ∑ j ∈ M.erase i, f j +
      ∑ j ∈ Finset.univ.filter (fun l => l ∉ M ∧ l ≠ i), f j := by
  have h1 : (Finset.univ.erase i).filter (fun j => j ∈ M) = M.erase i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
  have h2 : (Finset.univ.erase i).filter (fun j => j ∉ M) =
      Finset.univ.filter (fun l => l ∉ M ∧ l ≠ i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  rw [← h1, ← h2, Finset.sum_filter_add_sum_filter_not]

section Family

variable {ζ : ℝ → ℝ} {ε : ℝ}

/-- A function which is a.e. strongly measurable on `[0, t]` and bounded there is interval integrable. -/
lemma vlc_int_of_bdd {F : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hm : AEStronglyMeasurable F (volume.restrict (Icc 0 t))) {C : ℝ} (hC : ∀ u ∈ Icc 0 t, ‖F u‖ ≤ C) :
    IntervalIntegrable F volume 0 t := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_Icc_lt_top : volume (Icc 0 t) < ⊤)⟩
  have hI : Integrable F (volume.restrict (Icc 0 t)) :=
    Integrable.of_bound hm C (by filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu using hC u hu)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  exact (show IntegrableOn F (Icc 0 t) volume from hI).mono_set Ioc_subset_Icc_self

/-- A finite sum of indicators of measurable sets of a.e. strongly measurable functions is a.e. strongly measurable. -/
lemma vlc_aesm_sum {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Finset κ) (p : κ → Set ℝ)
    (g : κ → ℝ → E) (t : ℝ) (hp : ∀ k, MeasurableSet (p k))
    (hg : ∀ k ∈ K, AEStronglyMeasurable (g k) (volume.restrict (Icc 0 t))) :
    AEStronglyMeasurable (fun u => ∑ k ∈ K, (p k).indicator (g k) u) (volume.restrict (Icc 0 t)) :=
by
  have h := Finset.aestronglyMeasurable_sum K (fun k hk => (hg k hk).indicator (hp k))
  convert h using 1
  funext u
  simp [Finset.sum_apply]

/-- The set where the label `l` is not current, and `l ≠ j`, is measurable. -/
lemma vlc_meas_S (I : Finset (Fin N)) (e : Fin N → ℝ) (l j : Fin N) :
    MeasurableSet {u : ℝ | ¬(l ∈ I ∧ e l ≤ u) ∧ l ≠ j} := by
  by_cases hj : l = j
  · simp [hj]
  · by_cases h : l ∈ I
    · have : {u : ℝ | ¬(l ∈ I ∧ e l ≤ u) ∧ l ≠ j} = Iio (e l) := by
        ext u; simp [h, hj, not_le]
      rw [this]; exact measurableSet_Iio
    · have : {u : ℝ | ¬(l ∈ I ∧ e l ≤ u) ∧ l ≠ j} = univ := by
        ext u; simp [h, hj]
      rw [this]; exact MeasurableSet.univ

/-- The derivative of the sum of the bumps: the velocity derivative at `v` applied to `w` is the sum of the
derivatives of the bumps with the factor `R⁻¹`. -/
lemma vlc_Psi_smul {n : ℕ} (R : ℝ) (c : Fin n → Phase) (τ : Fin n → ℝ) (u : ℝ) (v w : Pos) :
    fderiv ℝ (fun v => Work.bumps vlc_psi 1 R c τ False u (0, v)) v w =
      ∑ α ∈ Finset.univ.filter (fun α => u < τ α), fderiv ℝ vlc_psi (R⁻¹ • (v - (c α).2)) (R⁻¹ • w) := by
  rw [vlc_fderiv_bumps]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [map_smul, smul_eq_mul]

/-- The bump derivative has norm at most `R⁻¹ L` when the centres are `100 R` apart. -/
lemma vlc_Psi_le {n : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (hLb : ∀ x : Pos, ‖fderiv ℝ vlc_psi x‖ ≤ L)
    (c : Fin n → Phase) (τ : Fin n → ℝ) (u : ℝ) (hsep : ∀ α β, α ≠ β → 100 * R ≤ ‖(c α).2 - (c β).2‖)
    (v w : Pos) :
    fderiv ℝ (fun v => Work.bumps vlc_psi 1 R c τ False u (0, v)) v w ≤ R⁻¹ * L * ‖w‖ := by
  rw [vlc_Psi_smul]
  have h' := vlc_bump_term_le R hR (fun α => (c α).2) (Finset.univ.filter (fun α => u < τ α)) v w
    (fun α _ β _ hne => hsep α β hne) hL hLb
  calc _ ≤ |∑ α ∈ Finset.univ.filter (fun α => u < τ α), fderiv ℝ vlc_psi (R⁻¹ • (v - (c α).2)) (R⁻¹ • w)| :=
        le_abs_self _
    _ = ‖∑ α ∈ Finset.univ.filter (fun α => u < τ α), fderiv ℝ vlc_psi (R⁻¹ • (v - (c α).2)) (R⁻¹ • w)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ _ := h'

/-- The bump derivative as a function of time: continuous if the velocity and the vector are. -/
lemma vlc_g_cont' {v : ℝ → Pos} {w : ℝ → Pos} {tf : ℝ} (z : Pos) (R : ℝ)
    (hv : ContinuousOn v (Icc 0 tf)) (hw : ContinuousOn w (Icc 0 tf)) :
    ContinuousOn (fun u => fderiv ℝ vlc_psi (R⁻¹ • (v u - z)) (w u)) (Icc 0 tf) := by
  have hgc : ContinuousOn (fun u => R⁻¹ • (v u - z)) (Icc 0 tf) := (hv.sub continuousOn_const).const_smul R⁻¹
  have h1 : ContinuousOn (fun u => fderiv ℝ vlc_psi (R⁻¹ • (v u - z))) (Icc 0 tf) :=
    (vlc_psi_contDiff.continuous_fderiv (by simp)).comp_continuousOn hgc
  exact h1.clm_apply hw

/-- The force of the pair `(i, j)` on the velocity, as in `Work.acc`, is continuous on `[0, t]` (for `i ≠ j`). -/
lemma vlc_acc_pieces (I : Finset (Fin N)) (e : Fin N → ℝ) (γ : ℝ → Config N) (ζ : ℝ → ℝ) (ε : ℝ) (u : ℝ)
    (j : Fin N) :
    Work.acc ζ ε (Sparse.members I e u) (γ u) j =
      ∑ l : Fin N, {v : ℝ | ¬(l ∈ I ∧ e l ≤ v) ∧ l ≠ j}.indicator
        (fun v => charge N • coreForce ζ ε ((γ v j).1 - (γ v l).1)) u := by
  unfold Work.acc
  rw [Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases hl : l ∈ I ∧ e l ≤ u <;> by_cases hj : l = j <;> simp [Sparse.members, Set.indicator_apply, hl, hj]

/-- The velocity force on the label `j` of the full system at time `u`. -/
noncomputable def vlcA (ζ : ℝ → ℝ) (ε : ℝ) (γ : ℝ → Config N) (j : Fin N) (u : ℝ) : Pos :=
  charge N • ∑ k ∈ Finset.univ.erase j, coreForce ζ ε ((γ u j).1 - (γ u k).1)

/-- The pair force `F_jk` at time `u`. -/
noncomputable def vlcF (ζ : ℝ → ℝ) (ε : ℝ) (γ : ℝ → Config N) (j k : Fin N) (u : ℝ) : Pos :=
  charge N • coreForce ζ ε ((γ u j).1 - (γ u k).1)

lemma vlcA_eq (ζ : ℝ → ℝ) (ε : ℝ) (γ : ℝ → Config N) (j : Fin N) (u : ℝ) :
    vlcA ζ ε γ j u = ∑ k ∈ Finset.univ.erase j, vlcF ζ ε γ j k u := by
  unfold vlcA vlcF; rw [Finset.smul_sum]

/-- A finite sum of indicators (`if`-form) of continuous functions is interval integrable. -/
lemma vlc_ii_ite {κ : Type*} (K : Finset κ) {t : ℝ} (ht : 0 ≤ t) (P : κ → Set ℝ) (g : κ → ℝ → ℝ)
    (hP : ∀ k, MeasurableSet (P k)) (hg : ∀ k ∈ K, ContinuousOn (g k) (Icc 0 t)) :
    IntervalIntegrable (fun u => ∑ k ∈ K, if u ∈ P k then g k u else 0) volume 0 t := by
  have h := IntervalIntegrable.sum K (fun k hk => vlc_ite_int ht (hP k) (hg k hk))
  convert h using 1
  funext u
  simp [Finset.sum_apply]

/-- The indicator of a measurable set of an interval integrable function is interval integrable. -/
lemma vlc_ite_of_int {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t) {P : Set ℝ}
    (hP : MeasurableSet P) : IntervalIntegrable (fun u => if u ∈ P then f u else 0) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hf ⊢
  have h := hf.indicator hP
  convert h using 1
  funext u
  simp [Set.indicator_apply]

/-- The norm of a finite sum of indicators of continuous vector functions is interval integrable. -/
lemma vlc_norm_sum_int {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Finset κ) {t : ℝ}
    (ht : 0 ≤ t) (P : κ → Set ℝ) (g : κ → ℝ → E) (hP : ∀ k, MeasurableSet (P k))
    (hg : ∀ k ∈ K, ContinuousOn (g k) (Icc 0 t)) :
    IntervalIntegrable (fun u => ‖∑ k ∈ K, (P k).indicator (g k) u‖) volume 0 t := by
  have hm : AEStronglyMeasurable (fun u => ∑ k ∈ K, (P k).indicator (g k) u)
      (volume.restrict (Icc 0 t)) :=
    vlc_aesm_sum K P g t hP (fun k hk => (hg k hk).aestronglyMeasurable measurableSet_Icc)
  have hb : ∀ k, ∃ C : ℝ, k ∈ K → ∀ u ∈ Icc 0 t, ‖g k u‖ ≤ C := fun k => by
    by_cases hk : k ∈ K
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg k hk)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose C hC using hb
  refine vlc_int_of_bdd ht hm.norm (C := ∑ k ∈ K, C k) (fun u hu => ?_)
  rw [norm_norm]
  calc ‖∑ k ∈ K, (P k).indicator (g k) u‖ ≤ ∑ k ∈ K, ‖(P k).indicator (g k) u‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ K, C k := Finset.sum_le_sum fun k hk =>
        (norm_indicator_le_norm_self _ _).trans (hC k hk u hu)

/-- The set of times `a ≤ u < c` is measurable. -/
lemma vlc_set_meas2 (a c : ℝ) : MeasurableSet {u : ℝ | a ≤ u ∧ u < c} := by
  have : {u : ℝ | a ≤ u ∧ u < c} = Ici a ∩ Iio c := by ext u; simp
  rw [this]; exact measurableSet_Ici.inter measurableSet_Iio

lemma vlc_set_meas3 (a b c : ℝ) : MeasurableSet {u : ℝ | a ≤ u ∧ b ≤ u ∧ u < c} := by
  have : {u : ℝ | a ≤ u ∧ b ≤ u ∧ u < c} = Ici a ∩ (Ici b ∩ Iio c) := by ext u; simp [and_assoc]
  rw [this]; exact measurableSet_Ici.inter (measurableSet_Ici.inter measurableSet_Iio)

/-- **The bump balance summed over the labels and the centres, with the internal and external parts.**
A family of centres `z_α = v_{i_α}(τ_α)`, `100 R`-separated, and labels launched far from them, satisfies
`n' ≤ |Z_B| + R⁻¹ L ∫ Σ ‖acc‖`. -/
lemma vlc_family_le {n : ℕ} (P : Work.Pars) (ζ : ℝ → ℝ) (γ : ℝ → Config N) {t R L : ℝ} (ht : 0 ≤ t)
    (hR : 0 < R) (hL : 0 ≤ L) (hLb : ∀ x : Pos, ‖fderiv ℝ vlc_psi x‖ ≤ L)
    (I : Finset (Fin N)) (e : Fin N → ℝ) (he : ∀ i ∈ I, 0 ≤ e i ∧ e i ≤ t)
    (hv : ∀ i ∈ I, ∀ u ∈ Icc 0 t, HasDerivWithinAt (fun s => (γ s i).2) (vlcA ζ P.ε γ i u) (Icc 0 t) u)
    (hcont : ∀ i j, ContinuousOn (fun u => coreForce ζ P.ε ((γ u i).1 - (γ u j).1)) (Icc 0 t))
    (c : Fin n → Phase) (τ : Fin n → ℝ) (i : Fin n → Fin N) (hτ : ∀ α, τ α ∈ Icc 0 t)
    (hi : ∀ α, i α ∈ I ∧ e (i α) ≤ τ α) (hc : ∀ α, (c α).2 = (γ (τ α) (i α)).2)
    (h0 : ∀ j ∈ I, ∀ α, e j ≤ τ α → vlc_psi (R⁻¹ • ((γ (e j) j).2 - (c α).2)) = 0)
    (hsep : ∀ α β, α ≠ β → 100 * R ≤ ‖(c α).2 - (c β).2‖) :
    (n : ℝ) ≤ |Work.ZB ζ P I e γ t (fun u z => gradient (fun v => Work.bumps vlc_psi 1 R c τ False u (z.1, v)) z.2)| +
      R⁻¹ * L * ∫ u in (0 : ℝ)..t, ∑ j ∈ Sparse.members I e u, ‖Work.acc ζ P.ε (Sparse.members I e u) (γ u) j‖ := by
  have hcontF : ∀ i j, ContinuousOn (fun u => vlcF ζ P.ε γ i j u) (Icc 0 t) :=
    fun i j => (hcont i j).const_smul (charge N)
  have hvc : ∀ i ∈ I, ContinuousOn (fun s => (γ s i).2) (Icc 0 t) :=
    fun i hi u hu => (hv i hi u hu).continuousWithinAt
  have hac : ∀ i ∈ I, ContinuousOn (vlcA ζ P.ε γ i) (Icc 0 t) := fun i _ => by
    have : vlcA ζ P.ε γ i = fun u => ∑ k ∈ Finset.univ.erase i, vlcF ζ P.ε γ i k u := funext (vlcA_eq ζ P.ε γ i)
    rw [this]
    exact continuousOn_finsetSum _ (fun k _ => hcontF i k)
  -- (1) the lower bound: each family element contributes one
  have hlow : (n : ℝ) ≤ ∑ α : Fin n, ∑ j ∈ I.filter (fun j => e j ≤ τ α),
      vlc_psi (R⁻¹ • ((γ (τ α) j).2 - (c α).2)) := by
    have key : ∀ α : Fin n, (1 : ℝ) ≤ ∑ j ∈ I.filter (fun j => e j ≤ τ α),
        vlc_psi (R⁻¹ • ((γ (τ α) j).2 - (c α).2)) := by
      intro α
      have hmem : i α ∈ I.filter (fun j => e j ≤ τ α) := Finset.mem_filter.2 (hi α)
      have h1 : vlc_psi (R⁻¹ • ((γ (τ α) (i α)).2 - (c α).2)) = 1 := by
        rw [hc α, sub_self, smul_zero]; exact vlc_psi_one (by simp)
      calc (1 : ℝ) = vlc_psi (R⁻¹ • ((γ (τ α) (i α)).2 - (c α).2)) := h1.symm
        _ ≤ _ := Finset.single_le_sum (f := fun j => vlc_psi (R⁻¹ • ((γ (τ α) j).2 - (c α).2)))
            (fun j _ => (vlc_psi_range _).1) hmem
    calc (n : ℝ) = ∑ _α : Fin n, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun α _ => key α)
  -- (2) the sum equals the integral of the velocity derivative of the active bumps
  have hsum := vlc_sum_eq_integral (R := R) I ht e (fun j s => (γ s j).2) (vlcA ζ P.ε γ) (fun α => (c α).2) τ
    (fun α => ⟨(hτ α).1, (hτ α).2⟩) (fun j hj => he j hj) hv (fun j hj => hac j hj) (fun j hj α hle => h0 j hj α hle)
  -- (3) the integrand splits into the internal and the external parts
  set Ψ : ℝ → Pos → ℝ := fun u v => Work.bumps vlc_psi 1 R c τ False u (0, v) with hΨ
  have hΨeq : ∀ (u : ℝ) (x : Pos), (fun v => Work.bumps vlc_psi 1 R c τ False u (x, v)) = Ψ u := by
    intro u x; funext v; simp [hΨ, Work.bumps]
  set Z : ℝ → ℝ := fun u => ∑ i ∈ Sparse.members I e u, ∑ j ∈ Sparse.members I e u,
    fderiv ℝ (Ψ u) (γ u i).2 (vlcF ζ P.ε γ i j u) with hZ
  set X : ℝ → ℝ := fun u => ∑ j ∈ Sparse.members I e u,
    fderiv ℝ (Ψ u) (γ u j).2 (Work.acc ζ P.ε (Sparse.members I e u) (γ u) j) with hX
  set J : ℝ → ℝ := fun u => ∑ j ∈ I.filter (fun j => e j ≤ u), ∑ α ∈ Finset.univ.filter (fun α => u < τ α),
    fderiv ℝ vlc_psi (R⁻¹ • ((γ u j).2 - (c α).2)) (R⁻¹ • vlcA ζ P.ε γ j u) with hJ
  have hdiag : ∀ u j, fderiv ℝ (Ψ u) (γ u j).2 (vlcF ζ P.ε γ j j u) = 0 := by
    intro u j; simp [vlcF, sub_self, vlc_coreForce_zero]
  have hF : ∀ u i j, vlcF ζ P.ε γ j i u = -vlcF ζ P.ε γ i j u := by
    intro u i j; unfold vlcF; rw [← neg_sub ((γ u i).1) ((γ u j).1), vlc_coreForce_neg, smul_neg]
  have hF0 : ∀ u i, vlcF ζ P.ε γ i i u = 0 := by
    intro u i; simp [vlcF, vlc_coreForce_zero]
  have hJZX : ∀ u, J u = Z u + X u := by
    intro u
    have h1 : J u = ∑ j ∈ Sparse.members I e u, fderiv ℝ (Ψ u) (γ u j).2 (vlcA ζ P.ε γ j u) := by
      simp only [hJ, hΨ, Sparse.members]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [vlc_Psi_smul]
    have h2 : ∀ j ∈ Sparse.members I e u, fderiv ℝ (Ψ u) (γ u j).2 (vlcA ζ P.ε γ j u) =
        ∑ k ∈ (Sparse.members I e u).erase j, fderiv ℝ (Ψ u) (γ u j).2 (vlcF ζ P.ε γ j k u) +
          fderiv ℝ (Ψ u) (γ u j).2 (Work.acc ζ P.ε (Sparse.members I e u) (γ u) j) := by
      intro j _
      have hacc : Work.acc ζ P.ε (Sparse.members I e u) (γ u) j =
          ∑ l ∈ Finset.univ.filter (fun l => l ∉ Sparse.members I e u ∧ l ≠ j), vlcF ζ P.ε γ j l u := by
        unfold Work.acc vlcF; rw [Finset.smul_sum]
      rw [vlcA_eq, vlc_split_sum (Sparse.members I e u) j (fun k => vlcF ζ P.ε γ j k u), hacc,
        map_add, map_sum]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      exact Finset.sum_erase (f := fun k => fderiv ℝ (Ψ u) (γ u j).2 (vlcF ζ P.ε γ j k u)) _ (hdiag u j)
  have hZB : Work.ZB ζ P I e γ t (fun u z => gradient (fun v => Work.bumps vlc_psi 1 R c τ False u (z.1, v)) z.2)
      = ∫ u in (0 : ℝ)..t, Z u := by
    unfold Work.ZB Work.pairs
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [hΨeq]
    exact vlc_zb_sum (Sparse.members I e u) (Ψ u) (fun i => (γ u i).2) (fun i j => vlcF ζ P.ε γ i j u)
      (fun i j => hF u i j) (fun i => hF0 u i)
  have ht' : (0 : ℝ) ≤ t := ht
  -- the three integrands as finite sums of indicators of continuous functions
  have hΨd : ∀ (u : ℝ) (x w : Pos), fderiv ℝ (Ψ u) x w =
      ∑ α ∈ Finset.univ.filter (fun α => u < τ α), fderiv ℝ vlc_psi (R⁻¹ • (x - (c α).2)) (R⁻¹ • w) :=
    fun u x w => vlc_Psi_smul R c τ u x w
  have hZrep : ∀ u, Z u = ∑ k ∈ I ×ˢ (I ×ˢ (Finset.univ : Finset (Fin n))),
      (if u ∈ {u : ℝ | e k.1 ≤ u ∧ e k.2.1 ≤ u ∧ u < τ k.2.2} then
        fderiv ℝ vlc_psi (R⁻¹ • ((γ u k.1).2 - (c k.2.2).2)) (R⁻¹ • vlcF ζ P.ε γ k.1 k.2.1 u) else 0) := by
    intro u
    simp only [hZ, Finset.sum_product, Sparse.members, Finset.sum_filter, hΨd, Set.mem_setOf_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h1 : e i ≤ u
    · simp only [h1, if_true, true_and]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h2 : e j ≤ u
      · simp only [h2, if_true, true_and]
      · simp [h2]
    · simp [h1]
  have hZint : IntervalIntegrable Z volume 0 t := by
    have hfun : Z = fun u => ∑ k ∈ I ×ˢ (I ×ˢ (Finset.univ : Finset (Fin n))),
        (if u ∈ {u : ℝ | e k.1 ≤ u ∧ e k.2.1 ≤ u ∧ u < τ k.2.2} then
          fderiv ℝ vlc_psi (R⁻¹ • ((γ u k.1).2 - (c k.2.2).2)) (R⁻¹ • vlcF ζ P.ε γ k.1 k.2.1 u) else 0) :=
      funext hZrep
    have hg : ∀ k ∈ I ×ˢ (I ×ˢ (Finset.univ : Finset (Fin n))), ContinuousOn
        (fun u => fderiv ℝ vlc_psi (R⁻¹ • ((γ u k.1).2 - (c k.2.2).2)) (R⁻¹ • vlcF ζ P.ε γ k.1 k.2.1 u))
        (Icc 0 t) := fun k hk => by
      have hi : k.1 ∈ I := (Finset.mem_product.1 hk).1
      exact vlc_g_cont' (v := fun u => (γ u k.1).2) (w := fun u => R⁻¹ • vlcF ζ P.ε γ k.1 k.2.1 u)
        (c k.2.2).2 R (hvc k.1 hi) ((hcontF k.1 k.2.1).const_smul R⁻¹)
    have key := vlc_ii_ite (I ×ˢ (I ×ˢ (Finset.univ : Finset (Fin n)))) ht'
      (fun k : Fin N × Fin N × Fin n => {u : ℝ | e k.1 ≤ u ∧ e k.2.1 ≤ u ∧ u < τ k.2.2})
      (fun k u => fderiv ℝ vlc_psi (R⁻¹ • ((γ u k.1).2 - (c k.2.2).2)) (R⁻¹ • vlcF ζ P.ε γ k.1 k.2.1 u))
      (fun k => vlc_set_meas3 _ _ _) hg
    rw [hfun]
    convert key
  have hJrep : ∀ u, J u = ∑ k ∈ I ×ˢ (Finset.univ : Finset (Fin n)),
      (if u ∈ {u : ℝ | e k.1 ≤ u ∧ u < τ k.2} then
        fderiv ℝ vlc_psi (R⁻¹ • ((γ u k.1).2 - (c k.2).2)) (R⁻¹ • vlcA ζ P.ε γ k.1 u) else 0) := by
    intro u
    simp only [hJ, Finset.sum_product, Finset.sum_filter, Set.mem_setOf_eq]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h1 : e j ≤ u
    · simp only [h1, if_true]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      by_cases h3 : u < τ α <;> simp [h3]
    · simp [h1]
  have hJint : IntervalIntegrable J volume 0 t := by
    have hfun : J = fun u => ∑ k ∈ I ×ˢ (Finset.univ : Finset (Fin n)),
        (if u ∈ {u : ℝ | e k.1 ≤ u ∧ u < τ k.2} then
          fderiv ℝ vlc_psi (R⁻¹ • ((γ u k.1).2 - (c k.2).2)) (R⁻¹ • vlcA ζ P.ε γ k.1 u) else 0) :=
      funext hJrep
    have hg : ∀ k ∈ I ×ˢ (Finset.univ : Finset (Fin n)), ContinuousOn
        (fun u => fderiv ℝ vlc_psi (R⁻¹ • ((γ u k.1).2 - (c k.2).2)) (R⁻¹ • vlcA ζ P.ε γ k.1 u))
        (Icc 0 t) := fun k hk => by
      have hi : k.1 ∈ I := (Finset.mem_product.1 hk).1
      exact vlc_g_cont' (v := fun u => (γ u k.1).2) (w := fun u => R⁻¹ • vlcA ζ P.ε γ k.1 u)
        (c k.2).2 R (hvc k.1 hi) ((hac k.1 hi).const_smul R⁻¹)
    have key := vlc_ii_ite (I ×ˢ (Finset.univ : Finset (Fin n))) ht'
      (fun k : Fin N × Fin n => {u : ℝ | e k.1 ≤ u ∧ u < τ k.2})
      (fun k u => fderiv ℝ vlc_psi (R⁻¹ • ((γ u k.1).2 - (c k.2).2)) (R⁻¹ • vlcA ζ P.ε γ k.1 u))
      (fun k => vlc_set_meas2 _ _) hg
    rw [hfun]
    convert key
  -- the acceleration of the external part and its norm
  have hnorm_int : ∀ j, IntervalIntegrable
      (fun u => ‖Work.acc ζ P.ε (Sparse.members I e u) (γ u) j‖) volume 0 t := by
    intro j
    have hfun : (fun u => ‖Work.acc ζ P.ε (Sparse.members I e u) (γ u) j‖) =
        fun u => ‖∑ l ∈ (Finset.univ : Finset (Fin N)), {v : ℝ | ¬(l ∈ I ∧ e l ≤ v) ∧ l ≠ j}.indicator
          (fun v => charge N • coreForce ζ P.ε ((γ v j).1 - (γ v l).1)) u‖ := by
      funext u; rw [vlc_acc_pieces]
    rw [hfun]
    exact vlc_norm_sum_int _ ht' (fun l => {v : ℝ | ¬(l ∈ I ∧ e l ≤ v) ∧ l ≠ j})
      (fun l v => charge N • coreForce ζ P.ε ((γ v j).1 - (γ v l).1))
      (fun l => vlc_meas_S I e l j) (fun l _ => (hcont j l).const_smul (charge N))
  have hGsum : IntervalIntegrable
      (fun u => ∑ j ∈ Sparse.members I e u, ‖Work.acc ζ P.ε (Sparse.members I e u) (γ u) j‖) volume 0 t := by
    have hfun : (fun u => ∑ j ∈ Sparse.members I e u, ‖Work.acc ζ P.ε (Sparse.members I e u) (γ u) j‖) =
        fun u => ∑ j ∈ I, if u ∈ {u : ℝ | e j ≤ u} then
          ‖Work.acc ζ P.ε (Sparse.members I e u) (γ u) j‖ else 0 := by
      funext u; simp only [Sparse.members, Finset.sum_filter, Set.mem_setOf_eq]
    rw [hfun]
    have h := IntervalIntegrable.sum I (fun j _ => vlc_ite_of_int ht' (hnorm_int j) (P := {u : ℝ | e j ≤ u})
      measurableSet_Ici)
    convert h using 1
    funext u
    simp [Finset.sum_apply]
  -- the bound on the velocity derivative of the bumps along the external acceleration
  set X : ℝ → ℝ := fun u => ∑ j ∈ Sparse.members I e u, fderiv ℝ (Ψ u) (γ u j).2
    (Work.acc ζ P.ε (Sparse.members I e u) (γ u) j) with hX
  have hXle : ∀ u, X u ≤ R⁻¹ * L * ∑ j ∈ Sparse.members I e u,
      ‖Work.acc ζ P.ε (Sparse.members I e u) (γ u) j‖ := by
    intro u
    simp only [hX]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => vlc_Psi_le hR hL hLb c τ u hsep (γ u j).2 _)
  have hXfun : X = fun u => J u - Z u := funext fun u => by linarith [hJZX u]
  have hXint : IntervalIntegrable X volume 0 t := by rw [hXfun]; exact hJint.sub hZint
  have hGint : IntervalIntegrable (fun u => R⁻¹ * L * ∑ j ∈ Sparse.members I e u,
      ‖Work.acc ζ P.ε (Sparse.members I e u) (γ u) j‖) volume 0 t := hGsum.const_mul (R⁻¹ * L)
  have hXG := intervalIntegral.integral_mono_on ht hXint hGint (fun u _ => hXle u)
  rw [intervalIntegral.integral_const_mul] at hXG
  have hJsplit : ∫ u in (0 : ℝ)..t, J u = (∫ u in (0 : ℝ)..t, Z u) + ∫ u in (0 : ℝ)..t, X u := by
    rw [← intervalIntegral.integral_add hZint hXint]
    exact intervalIntegral.integral_congr (fun u _ => by simp only [hJZX u]; ring)
  rw [hZB]
  have habs := le_abs_self (∫ u in (0 : ℝ)..t, Z u)
  linarith [hlow, hsum, hJsplit, hXG, habs]

end Family

end ChaosF.Proofs
