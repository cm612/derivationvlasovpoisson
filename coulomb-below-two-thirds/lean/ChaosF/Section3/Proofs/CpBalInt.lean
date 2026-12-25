module

public import ChaosF.Section3.Proofs.CpBalA
public import ChaosF.Section3.Proofs.CpBalB4
public import ChaosF.Section3.Proofs.CpTime
public import ChaosF.Section3.Proofs.CpPC
public import ChaosF.Section3.Proofs.CpCont

/-! # Part F, Section 3: integrability helpers for `cp_balance` (FILE CpBalInt, prefix `cp_`)

Piecewise continuity of the non-derivative integrands of the integrated balance (used by the
four theorems `cp_int_Q`, `cp_int_acc`, `cp_int_sgn`, `cp_int_pair` of `CpBalB`):
* `cp_PC_Qp'`: the transport term `cp_Qp` along continuous trajectories (`ContinuousOn` version);
* `cp_acc_pc`: the exterior acceleration `Work.acc` of a label;
* `cp_Dg_pc`: the velocity derivative `fderiv` of `cp_g`, split over the slabs (`cp_fderiv_split`)
  and continuous on each slab (`cp_fd_cont`: joint smoothness of the box term in phase and time);
* `cp_PC_pairs`, `cp_mem_sum`, `cp_mem_erase`, `cp_mem_lt`: the sums over the active labels. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Transport of a piecewise continuous identity along an equality of functions. -/
lemma cp_PC_congr {E : Type*} [NormedAddCommGroup E] {t : ℝ} {f g : ℝ → E}
    (h : ∀ u, f u = g u) (hg : cp_PC t g) : cp_PC t f := by
  have e : f = g := funext h
  rw [e]
  exact hg

/-- A piecewise continuous function multiplied by a constant indicator. -/
lemma cp_PC_ite_prop {E : Type*} [NormedAddCommGroup E] {t : ℝ} {f : ℝ → E} (P : Prop) [Decidable P]
    (hf : cp_PC t f) : cp_PC t (fun u => if P then f u else 0) := by
  by_cases hP : P
  · simpa [hP] using hf
  · simpa [hP] using cp_PC_const (t := t) (0 : E)

/-- Positions and velocities of a system solution are continuous on `[0,t]`. -/
lemma cp_IS_cont {N : ℕ} {ζ : ℝ → ℝ} {ε t : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hγ : Sparse.IsSystem ζ ε Finset.univ 0 t γ f) (i : Fin N) :
    ContinuousOn (fun u => (γ u i).1) (Icc 0 t) ∧ ContinuousOn (fun u => (γ u i).2) (Icc 0 t) :=
  ⟨fun u hu => (hγ.position i (Finset.mem_univ i) u hu).continuousWithinAt,
    fun u hu => (hγ.velocity i (Finset.mem_univ i) u hu).continuousWithinAt⟩

/-- The sum over the active set as a sum over `A` of truncations `if entry ≤ u`. -/
lemma cp_mem_sum {β : Type*} [AddCommMonoid β] {N : ℕ} (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (t : ℝ) (g : Fin N → β) :
    ∑ i ∈ Sparse.members A entry t, g i = ∑ i ∈ A, if entry i ≤ t then g i else 0 := by
  unfold Sparse.members
  rw [Finset.sum_filter]

/-- Double sum over the active set with `erase`, as a double sum over `A`. -/
lemma cp_mem_erase {N : ℕ} (A : Finset (Fin N)) (entry : Fin N → ℝ) (t : ℝ)
    (K : Fin N → Fin N → ℝ) :
    ∑ i ∈ Sparse.members A entry t, ∑ l ∈ (Sparse.members A entry t).erase i, K i l =
      ∑ i ∈ A, if entry i ≤ t then ∑ l ∈ A, if entry l ≤ t then (if l ≠ i then K i l else 0) else 0
        else 0 := by
  unfold Sparse.members
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : entry i ≤ t
  · rw [if_pos hi, if_pos hi, ← Finset.filter_ne', Finset.sum_filter, Finset.sum_filter]
  · rw [if_neg hi, if_neg hi]

/-- Double sum over the active set with the filter `i < l`, as a double sum over `A`. -/
lemma cp_mem_lt {N : ℕ} (A : Finset (Fin N)) (entry : Fin N → ℝ) (t : ℝ) (K : Fin N → Fin N → ℝ) :
    ∑ i ∈ Sparse.members A entry t, ∑ l ∈ (Sparse.members A entry t).filter (fun l => i < l), K i l =
      ∑ i ∈ A, if entry i ≤ t then ∑ l ∈ A, if entry l ≤ t then (if i < l then K i l else 0) else 0
        else 0 := by
  unfold Sparse.members
  simp only [Finset.sum_filter]

/-- Double sums of truncations of piecewise continuous functions are piecewise continuous. -/
lemma cp_PC_pairs {E : Type*} [NormedAddCommGroup E] {N : ℕ} {t : ℝ} (A : Finset (Fin N))
    (entry : Fin N → ℝ) (K : Fin N → Fin N → ℝ → E) (hK : ∀ i l, cp_PC t (K i l)) :
    cp_PC t (fun u => ∑ i ∈ A, if entry i ≤ u then
      ∑ l ∈ A, if entry l ≤ u then K i l u else 0 else 0) :=
  cp_PC_sum A (fun i u => if entry i ≤ u then
      ∑ l ∈ A, if entry l ≤ u then K i l u else 0 else 0) fun i _ =>
    cp_PC_ite_le (entry i) (cp_PC_sum A (fun l u => if entry l ≤ u then K i l u else 0)
      fun l _ => cp_PC_ite_le (entry l) (hK i l))

/-- The transport term along continuous trajectories (`ContinuousOn` version of `cp_PC_Qp`). -/
lemma cp_PC_Qp' {t ε s w : ℝ} (hε : 0 < ε) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X : ℕ → cp_Lat → ℝ → Pos) (hX : ∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousOn (X m e) (Icc 0 t))
    (x v : ℝ → Pos) (hx : ContinuousOn x (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t)) :
    cp_PC t (fun u => cp_Qp ε s w M σ σ' a 𝒞 X u (x u) (v u)) := by
  have hterm : ∀ m ∈ M, cp_PC t (fun u => if u ∈ Ico (σ m) (σ' m) then s ^ 2 *
      ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e (x u) (v u) / (ε + ‖x u - X m e u‖) else 0) := by
    intro m hm
    refine cp_PC_ite_Ico _ _ (cp_PC_of_continuousOn ?_)
    refine ContinuousOn.mul continuousOn_const (continuousOn_finsetSum _ fun e he => ?_)
    refine ContinuousOn.div ?_ ?_ ?_
    · unfold cp_be
      refine mx_be_contDiff.continuous.comp_continuousOn ?_
      have hA : ContinuousOn (fun u => (u - σ m) • v u) (Icc 0 t) := by fun_prop
      have hB : ContinuousOn (fun u => x u - (u - σ m) • v u) (Icc 0 t) := by fun_prop
      have h1 : ContinuousOn (fun u => (a m * w)⁻¹ • (x u - (u - σ m) • v u)) (Icc 0 t) := by
        fun_prop
      have h2 : ContinuousOn (fun u => w⁻¹ • v u) (Icc 0 t) := by fun_prop
      exact (h1.prodMk h2).sub continuousOn_const
    · exact continuousOn_const.add ((hx.sub (hX m hm e he)).norm)
    · intro u _
      have := norm_nonneg (x u - X m e u)
      intro h0
      linarith
  have heq : (fun u => cp_Qp ε s w M σ σ' a 𝒞 X u (x u) (v u)) =
      fun u => ∑ m ∈ M, if u ∈ Ico (σ m) (σ' m) then s ^ 2 *
        ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e (x u) (v u) / (ε + ‖x u - X m e u‖) else 0 := by
    funext u
    unfold cp_Qp
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : u ∈ Ico (σ m) (σ' m) <;> simp [h]
  rw [heq]
  exact cp_PC_sum M (fun m u => if u ∈ Ico (σ m) (σ' m) then s ^ 2 *
        ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e (x u) (v u) / (ε + ‖x u - X m e u‖) else 0)
    (fun m hm => hterm m hm)

/-- The exterior acceleration of label `i` along a trajectory is piecewise continuous: the
active set changes only at the entry times, and `coreForce` is continuous. -/
lemma cp_acc_pc {N : ℕ} {ζ : ℝ → ℝ} {ε t : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε)
    (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (hγ : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 t)) (i : Fin N) :
    cp_PC t (fun u => Work.acc ζ ε (Sparse.members A entry u) (γ u) i) := by
  have e : ∀ u, Work.acc ζ ε (Sparse.members A entry u) (γ u) i = charge N • ∑ l ∈ Finset.univ,
      (fun l u => if (l ∉ Sparse.members A entry u ∧ l ≠ i) then
        coreForce ζ ε ((γ u i).1 - (γ u l).1) else 0) l u := by
    intro u
    unfold Work.acc
    rw [Finset.sum_filter]
  refine cp_PC_congr e ?_
  refine cp_PC_comp (Φ := fun x : Pos => charge N • x) (continuous_const_smul _)
    (cp_PC_sum (Finset.univ : Finset (Fin N)) (fun l u => if (l ∉ Sparse.members A entry u ∧ l ≠ i)
      then coreForce ζ ε ((γ u i).1 - (γ u l).1) else 0) fun l _ => ?_)
  have hc : ContinuousOn (fun u => coreForce ζ ε ((γ u i).1 - (γ u l).1)) (Icc 0 t) :=
    (cp_core_continuous hζ hε).comp_continuousOn ((hγ i).sub (hγ l))
  by_cases hl : l ∈ A
  · refine cp_PC_congr (g := fun u => if u < entry l then
        (if l ≠ i then coreForce ζ ε ((γ u i).1 - (γ u l).1) else 0) else 0) (fun u => ?_) ?_
    · by_cases h1 : u < entry l <;> by_cases h2 : l ≠ i <;>
        simp [Sparse.members, Finset.mem_filter, hl, not_le, h1, h2]
    · exact cp_PC_ite_lt (entry l) (cp_PC_ite_prop (l ≠ i) (cp_PC_of_continuousOn hc))
  · refine cp_PC_congr (g := fun u => if (l ≠ i) then coreForce ζ ε ((γ u i).1 - (γ u l).1) else 0)
      (fun u => ?_) (cp_PC_ite_prop (l ≠ i) (cp_PC_of_continuousOn hc))
    by_cases h2 : l ≠ i <;> simp [Sparse.members, Finset.mem_filter, hl, h2]

/-- The slab derivative of `cp_slabF` in the velocity variable, split over the boxes. -/
lemma cp_slab_fderiv {ε U s w : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (a σ : ℝ) (C : Finset cp_Lat)
    (X V : cp_Lat → ℝ → Pos) (u : ℝ) (x v acc : Pos) :
    fderiv ℝ (fun y => cp_slabF ε U s w a σ C X V u x y) v acc
      = s ^ 2 * ∑ e ∈ C, fderiv ℝ (fun y => cp_Psi ε U a w σ e ((u, X e u, V e u), (x, y))) v acc := by
  have hd : ∀ e ∈ C, HasFDerivAt (fun y => cp_Psi ε U a w σ e ((u, X e u, V e u), (x, y)))
      (fderiv ℝ (fun y => cp_Psi ε U a w σ e ((u, X e u, V e u), (x, y))) v) v := by
    intro e _
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => cp_Psi ε U a w σ e ((u, X e u, V e u), (x, y))) :=
      (cp_Psi_smooth hε hU a w σ e).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    exact (hc.differentiable (by simp) v).hasFDerivAt
  have hs := HasFDerivAt.fun_sum (u := C) fun e he => hd e he
  have h1 := hs.const_mul (s ^ 2)
  unfold cp_slabF
  rw [h1.fderiv]
  simp

/-- The box term is jointly smooth in (base point, phase), so its velocity derivative is continuous
along continuous data. -/
lemma cp_fd_cont {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Φ : E → F → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) (fun pz : E × F => Φ pz.1 pz.2))
    {t : ℝ} (p : ℝ → E) (q : ℝ → F) (b : ℝ → F) (hp : ContinuousOn p (Icc 0 t))
    (hq : ContinuousOn q (Icc 0 t)) (hb : ContinuousOn b (Icc 0 t)) :
    ContinuousOn (fun u => fderiv ℝ (Φ (p u)) (q u) (b u)) (Icc 0 t) := by
  have hc : Continuous (fun pz : E × F => iteratedFDeriv ℝ 1 (Φ pz.1) pz.2) :=
    (cp_iter_contDiff Φ hΦ 1).continuous
  have hT : ContinuousOn (fun u => iteratedFDeriv ℝ 1 (Φ (p u)) (q u)) (Icc 0 t) :=
    hc.comp_continuousOn (hp.prodMk hq)
  have hA : ContinuousOn (fun u => (fun _ : Fin 1 => b u)) (Icc 0 t) :=
    continuousOn_pi.2 fun _ => hb
  have hE := hT.prodMk hA
  have hev : ContinuousOn (fun u => iteratedFDeriv ℝ 1 (Φ (p u)) (q u) (fun _ : Fin 1 => b u))
      (Icc 0 t) := ContinuousEval.continuous_eval.comp_continuousOn hE
  refine ContinuousOn.congr hev fun u _ => ?_
  rw [iteratedFDeriv_one_apply]

/-- The velocity derivative of `cp_g` along a piecewise continuous family: continuous on each slab
window, with the window indicators. -/
lemma cp_Dg_pc {ε U s w : ℝ} (hε : 0 < ε) (hU : U ≠ 0) {t : ℝ} (M : Finset ℕ)
    (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos)
    (hXV : ∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousOn (X m e) (Icc 0 t) ∧ ContinuousOn (V m e) (Icc 0 t))
    (x q W : ℝ → Pos) (hx : ContinuousOn x (Icc 0 t)) (hq : ContinuousOn q (Icc 0 t))
    (hW : ContinuousOn W (Icc 0 t)) :
    cp_PC t (fun u => fderiv ℝ (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u (x u) v) (q u) (W u)) := by
  have heq : (fun u => fderiv ℝ (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u (x u) v) (q u) (W u)) =
      fun u => ∑ m ∈ M, if u ∈ Ico (σ m) (σ' m) then
        fderiv ℝ (fun y => cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u (x u) y) (q u) (W u)
        else 0 :=
    funext fun u => cp_fderiv_split hε hU M σ σ' a 𝒞 X V u (x u) (q u) (W u)
  rw [heq]
  refine cp_PC_sum M _ fun m hm => cp_PC_ite_Ico (σ m) (σ' m) (cp_PC_of_continuousOn ?_)
  have hslab : ContinuousOn (fun u => s ^ 2 * ∑ e ∈ 𝒞 m,
      fderiv ℝ (fun y => cp_Psi ε U (a m) w (σ m) e ((u, X m e u, V m e u), (x u, y))) (q u) (W u))
      (Icc 0 t) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun e he => ?_)
    have hΦe : ContDiff ℝ (⊤ : ℕ∞) (fun pz : ((ℝ × Pos × Pos) × Pos) × Pos =>
        cp_Psi ε U (a m) w (σ m) e (pz.1.1, (pz.1.2, pz.2))) :=
      (cp_Psi_smooth hε hU (a m) w (σ m) e).comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
    have hp : ContinuousOn (fun u : ℝ => ((u, X m e u, V m e u), x u)) (Icc 0 t) :=
      ((continuousOn_id' (Icc 0 t)).prodMk
        (((hXV m hm e he).1).prodMk ((hXV m hm e he).2))).prodMk hx
    exact cp_fd_cont (E := (ℝ × Pos × Pos) × Pos) (F := Pos)
      (fun (pz : (ℝ × Pos × Pos) × Pos) (y : Pos) => cp_Psi ε U (a m) w (σ m) e (pz.1, (pz.2, y)))
      hΦe (fun u : ℝ => ((u, X m e u, V m e u), x u)) q W hp hq hW
  exact hslab.congr fun u _ => cp_slab_fderiv hε hU (a m) (σ m) (𝒞 m) (X m) (V m) u (x u) (q u) (W u)

/-- The summand of `cp_int_sgn` for the labels `i, l` at time `u`. -/
noncomputable def cp_Tsgn {N : ℕ} (ζ : ℝ → ℝ) (ε U s w : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (γ : ℝ → Config N) (u : ℝ) (i l : Fin N) :
    ℝ :=
  (fderiv ℝ (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u i).2
    - fderiv ℝ (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u (γ u l).1 v) (γ u l).2)
    (charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1))

/-- The summand of `cp_int_sgn` is piecewise continuous. -/
lemma cp_Tsgn_pc {N : ℕ} {ζ : ℝ → ℝ} {ε U s w : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε) (hU : U ≠ 0)
    {t : ℝ} (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos)
    (hXV : ∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousOn (X m e) (Icc 0 t) ∧ ContinuousOn (V m e) (Icc 0 t))
    (γ : ℝ → Config N) (hγ : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 t) ∧
      ContinuousOn (fun u => (γ u i).2) (Icc 0 t)) (i l : Fin N) :
    cp_PC t (fun u => cp_Tsgn ζ ε U s w M σ σ' a 𝒞 X V γ u i l) := by
  have hW : ContinuousOn (fun u => charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)) (Icc 0 t) :=
    (continuous_const_smul (charge N)).comp_continuousOn
      ((cp_core_continuous hζ hε).comp_continuousOn ((hγ i).1.sub (hγ l).1))
  have h1 := cp_Dg_pc (s := s) (w := w) hε hU M σ σ' a 𝒞 X V hXV (fun u => (γ u l).1) (fun u => (γ u i).2)
    (fun u => charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)) (hγ l).1 (hγ i).2 hW
  have h2 := cp_Dg_pc (s := s) (w := w) hε hU M σ σ' a 𝒞 X V hXV (fun u => (γ u l).1) (fun u => (γ u l).2)
    (fun u => charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)) (hγ l).1 (hγ l).2 hW
  exact cp_PC_sub h1 h2

/-- The summand of `cp_int_pair` (before the truncations). -/
noncomputable def cp_Pterm {N : ℕ} (ζ : ℝ → ℝ) (ε s w U : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X : ℕ → cp_Lat → ℝ → Pos) (γ : ℝ → Config N) (u : ℝ) (i l : Fin N) :
    ℝ :=
  ‖(γ u i).1 - (γ u l).1‖ * Sparse.pairF ζ ε (γ u) i l
    * (cp_Qp ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w)
      + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2))

/-- The summand of `cp_int_pair` is piecewise continuous. -/
lemma cp_Pterm_pc {N : ℕ} {ζ : ℝ → ℝ} {ε s w U : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε)
    {t : ℝ} (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat) (X : ℕ → cp_Lat → ℝ → Pos)
    (hX : ∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousOn (X m e) (Icc 0 t))
    (γ : ℝ → Config N) (hγ : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 t) ∧
      ContinuousOn (fun u => (γ u i).2) (Icc 0 t)) (i l : Fin N) :
    cp_PC t (fun u => cp_Pterm ζ ε s w U M σ σ' a 𝒞 X γ u i l) := by
  have hdiff : ContinuousOn (fun u => (γ u i).1 - (γ u l).1) (Icc 0 t) := (hγ i).1.sub (hγ l).1
  have hnorm : cp_PC t (fun u => ‖(γ u i).1 - (γ u l).1‖) :=
    cp_PC_of_continuousOn hdiff.norm
  have hpair : cp_PC t (fun u => Sparse.pairF ζ ε (γ u) i l) :=
    cp_PC_of_continuousOn (continuousOn_const.mul
      (((cp_core_continuous hζ hε).comp_continuousOn hdiff).norm))
  have hAA : cp_PC t (fun u => s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹)
      / (U * w ^ 2)) := by
    have h0 : cp_PC t (fun u => ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) := by
      simp only [Finset.sum_filter]
      exact cp_PC_sum M (fun m u => if u ∈ Ico (σ m) (σ' m) then (a m)⁻¹ else 0)
        (fun m _ => cp_PC_ite_Ico (σ m) (σ' m) (cp_PC_const _))
    exact cp_PC_comp (Φ := fun z : ℝ => s ^ 2 * z / (U * w ^ 2))
      ((continuous_const.mul continuous_id).div_const _) h0
  have hQd : cp_PC t (fun u => cp_Qp ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 / (U * w)) :=
    cp_PC_comp (Φ := fun z : ℝ => z / (U * w)) (continuous_id.div_const _)
      (cp_PC_Qp' hε M σ σ' a 𝒞 X hX (fun u => (γ u i).1) (fun u => (γ u i).2) (hγ i).1 (hγ i).2)
  exact cp_PC_mul (cp_PC_mul hnorm hpair) (cp_PC_add hQd hAA)

end ChaosF.Proofs
