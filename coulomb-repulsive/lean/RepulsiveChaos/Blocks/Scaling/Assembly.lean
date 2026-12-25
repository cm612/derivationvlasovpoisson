module
public import RepulsiveChaos.Blocks.Scaling.Paths
public import RepulsiveChaos.Blocks.Scaling.Velocity
public import RepulsiveChaos.Blocks.Scaling.Params
public import RepulsiveChaos.Blocks.Scaling.Occupation
public import RepulsiveChaos.Blocks.Scaling.ImpulseChange
public import RepulsiveChaos.Blocks.Scaling.SignedChange
public import RepulsiveChaos.Long.Observations
public import RepulsiveChaos.Long.Endgame
public import RepulsiveChaos.Infra.ProfileMin

@[expose] public section
namespace RepulsiveChaos
open scoped RepulsiveChaos.MinProfile
open MeasureTheory Set Classical

/-- Stress parameters of the rescaled block (`N` labels, budget `blockBudget b`, dimensionless time `t W/core`). -/
noncomputable def rsParams {N : ℕ} (b : PhysicalBlock N) (t B : ℝ) : StressParams :=
  ⟨N, blockBudget b, t*bumpW b.δ N/coreRadius b.δ N, 5, b.δ, b.σ, localLambda b.δ N, B⟩

/-- Scaled paths of the whole physical block on all labels, with no exterior force. -/
noncomputable def rsFull {N : ℕ} (b : PhysicalBlock N) : StressPaths N where
  x := fun u i => (coreRadius b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1
  v := fun u i => (bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).2
  f := fun _ _ => 0

/-- Increasing enumeration of the final set as labels of the block. -/
noncomputable def rsEmb {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) :
    Fin (finalBlockSet b es t).card ↪ Fin N :=
  ((finalBlockSet b es t).orderEmbOfFin rfl).toEmbedding

/-- Selected paths on the final set; the exterior force comes from the labels outside it. -/
noncomputable def rsSel {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t B : ℝ) :
    StressPaths (finalBlockSet b es t).card where
  x := fun u i => (rsFull b).x u (rsEmb b es t i)
  v := fun u i => (rsFull b).v u (rsEmb b es t i)
  f := fun u i => ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range (rsEmb b es t)),
    dimForce (rsParams b t B) (relR (rsFull b) u (rsEmb b es t i) j) •
      relN (rsFull b) u (rsEmb b es t i) j

lemma rs_relR_full {N : ℕ} (b : PhysicalBlock N) (hN : 2 ≤ N) (u : ℝ) (i j : Fin N) :
    relR (rsFull b) u i j
      = ‖(blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1
          - (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) j).1‖ / coreRadius b.δ N := by
  have hc := rs_core_pos b.δ N hN
  simp only [relR, relX, rsFull]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
  ring

lemma rs_relN_full {N : ℕ} (b : PhysicalBlock N) (hN : 2 ≤ N) (u : ℝ) (i j : Fin N) :
    relN (rsFull b) u i j
      = ‖(blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1
          - (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) j).1‖⁻¹ •
        ((blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1
          - (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) j).1) := by
  have hc := rs_core_pos b.δ N hN
  have hX : relX (rsFull b) u i j
      = (coreRadius b.δ N)⁻¹ • ((blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1
          - (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) j).1) := by
    simp only [relX, rsFull]
    rw [smul_sub]
  unfold relN
  rw [rs_relR_full b hN, hX, smul_smul]
  congr 1
  rw [inv_div]
  field_simp

lemma rs_dimAccel_full {N : ℕ} (b : PhysicalBlock N) (hN : 2 ≤ N) (t B u : ℝ) (i : Fin N) :
    dimAccel (rsParams b t B) (rsFull b) u i
      = ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
        dimForce (rsParams b t B) (‖(blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1
            - (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) j).1‖ / coreRadius b.δ N) •
          (‖(blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1
            - (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) j).1‖⁻¹ •
            ((blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1
              - (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) j).1)) := by
  unfold dimAccel
  have hf : (rsFull b).f u i = 0 := rfl
  rw [hf, add_zero]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [rs_relR_full b hN, rs_relN_full b hN]

/-- Distinct labels of the scaled block have positive scaled distance at every time. -/
lemma rs_full_distinct {N : ℕ} (b : PhysicalBlock N) (hN : 2 ≤ N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (u : ℝ) (i j : Fin N) (hij : i ≠ j) :
    0 < relR (rsFull b) u i j := by
  rw [rs_relR_full b hN]
  have hc := rs_core_pos b.δ N hN
  have hne : (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1
      - (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) j).1 ≠ 0 :=
    sub_ne_zero.mpr ((blockPath_regular b hg).2.1 _ i j hij)
  exact div_pos (norm_pos_iff.mpr hne) hc

/-- The scaled block paths are continuous in time. -/
lemma rs_full_continuous {N : ℕ} (b : PhysicalBlock N) (hN : 2 ≤ N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) :
    Continuous (fun u : ℝ => fun i : Fin N => (rsFull b).x u i) ∧
      Continuous (fun u : ℝ => fun i : Fin N => (rsFull b).v u i) := by
  have hc := rs_core_pos b.δ N hN
  have hW := rs_bump_pos b.δ N hN
  have hγ := (blockPath_regular b hg).1
  have hφ : Continuous (fun u : ℝ => coreRadius b.δ N*u/bumpW b.δ N) :=
    (continuous_const.mul continuous_id).div_const _
  have hγφ : Continuous (fun u : ℝ => blockPath b (coreRadius b.δ N*u/bumpW b.δ N)) := hγ.comp hφ
  constructor
  · refine continuous_pi (fun i => ?_)
    exact (continuous_fst.comp ((continuous_apply i).comp hγφ)).const_smul ((coreRadius b.δ N)⁻¹)
  · refine continuous_pi (fun i => ?_)
    exact (continuous_snd.comp ((continuous_apply i).comp hγφ)).const_smul ((bumpW b.δ N)⁻¹)

/-- Splitting a sum over the labels other than `e i` into the selected labels and the exterior ones. -/
lemma rs_split {n N : ℕ} {M : Type*} [AddCommMonoid M] (e : Fin n ↪ Fin N) (i : Fin n) (φ : Fin N → M) :
    ∑ j ∈ Finset.univ.filter (fun j => e i ≠ j), φ j
      = ∑ j' ∈ Finset.univ.filter (fun j' => i ≠ j'), φ (e j')
        + ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range e), φ j := by
  have hA : (Finset.univ.filter (fun j' => i ≠ j')).image e
      = (Finset.univ.filter (fun j => e i ≠ j)).filter (fun j => j ∈ Set.range e) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]
    constructor
    · rintro ⟨j', hj', rfl⟩
      exact ⟨e.injective.ne hj', ⟨j', rfl⟩⟩
    · rintro ⟨hne, j', rfl⟩
      exact ⟨j', fun h => hne (by rw [h]), rfl⟩
  have hA2 : (Finset.univ.filter (fun j => e i ≠ j)).filter (fun j => ¬ j ∈ Set.range e)
      = Finset.univ.filter (fun j => j ∉ Set.range e) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro hj
      refine ⟨fun h => hj ?_, hj⟩
      rw [← h]
      exact ⟨i, rfl⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j => e i ≠ j))
    (fun j => j ∈ Set.range e) φ, ← hA, hA2, Finset.sum_image (fun x _ y _ h => e.injective h)]

/-- The scaled block with the selected data is a valid full stress (`FullStress.Valid`). -/
lemma rs_full_valid {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 2 ≤ N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ : 0 < b.σ) (hσ' : b.σ < 1) (t B : ℝ) (ht : 0 ≤ t) :
    FullStress.Valid (rsParams b t B) (rsSel b es t B)
      ⟨rsFull b, rsEmb b es t⟩ := by
  have hc := rs_core_pos b.δ N hN
  have hW := rs_bump_pos b.δ N hN
  have hT0 : 0 ≤ (rsParams b t B).T := div_nonneg (mul_nonneg ht hW.le) hc.le
  obtain ⟨hcx, hcv⟩ := rs_full_continuous b hN hg
  refine ⟨fun i => ⟨((continuous_apply i).comp hcx).continuousOn,
    ((continuous_apply i).comp hcv).continuousOn⟩, fun s hs => ⟨?_, fun (i : Fin N) => ⟨rfl, ?_, ?_⟩,
    fun i => ⟨rfl, rfl, rfl⟩⟩⟩
  · intro i j hij
    exact rs_full_distinct b hN hg s i j hij
  · exact ((rescaled_paths_deriv b hg s i).1).hasDerivWithinAt
  · have h := full_vel_ode b hN hg hσ hσ' (rsParams b t B) rfl rfl rfl hT0 s hs i
    have h0 : coreRadius b.δ N * 0 / bumpW b.δ N = 0 := by simp
    show (bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) i).2
      = (bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*0/bumpW b.δ N) i).2
        + ∫ u in Icc 0 s, dimAccel (rsParams b t B) (rsFull b) u i
    rw [h0]
    simp only [rs_dimAccel_full b hN t B]
    exact h

lemma rs_pow_neg3 (x : ℝ) (hx : 0 ≤ x) : (1+x)^(-3:ℝ) = ((1+x)⁻¹)^3 := by
  rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast, inv_pow]

/-- The rescaled block satisfies the exterior occupation bound (from RS7). -/
theorem rs_exterior {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 2 ≤ N)
    (tb B Cocc : ℝ) (hocc : RegularOccupation b es tb Cocc) :
    ExteriorOccupation (rsParams b tb B) (rsSel b es tb B) ⟨rsFull b, rsEmb b es tb⟩ Cocc := by
  intro s hs i
  have hc := rs_core_pos b.δ N hN
  have hW := rs_bump_pos b.δ N hN
  have hsT : s ≤ tb*bumpW b.δ N/coreRadius b.δ N := hs.2
  have hu : coreRadius b.δ N*s/bumpW b.δ N ∈ Icc 0 tb := by
    refine ⟨div_nonneg (mul_nonneg hc.le hs.1) hW.le, ?_⟩
    rw [div_le_iff₀ hW]
    have h1 : coreRadius b.δ N*s ≤ coreRadius b.δ N*(tb*bumpW b.δ N/coreRadius b.δ N) :=
      mul_le_mul_of_nonneg_left hsT hc.le
    have h2 : coreRadius b.δ N*(tb*bumpW b.δ N/coreRadius b.δ N) = tb*bumpW b.δ N := by
      field_simp
    linarith
  have hF : ∀ u ∈ Icc 0 tb, blockActive b es u ⊆ finalBlockSet b es tb :=
    fun u hu => blockActive_mono b es hu.2
  have h7 := exterior_occupation_of_regular b es tb Cocc hocc (finalBlockSet b es tb) hF
    (coreRadius b.δ N*s/bumpW b.δ N) hu (rsEmb b es tb i)
  have hr : Set.range (rsEmb b es tb) = (finalBlockSet b es tb : Set (Fin N)) :=
    Finset.range_orderEmbOfFin _ _
  have hmem : rsEmb b es tb i ∈ finalBlockSet b es tb := by
    have : rsEmb b es tb i ∈ Set.range (rsEmb b es tb) := ⟨i, rfl⟩
    rw [hr] at this
    exact this
  have hset : Finset.univ.filter (fun j : Fin N => j ∉ Set.range (rsEmb b es tb))
      = Finset.univ.filter (fun j : Fin N => j ∉ finalBlockSet b es tb ∧ j ≠ rsEmb b es tb i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr, Finset.mem_coe]
    constructor
    · intro hj
      exact ⟨hj, fun h => hj (h ▸ hmem)⟩
    · intro hj
      exact hj.1
  have hconv : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ finalBlockSet b es tb ∧ j ≠ rsEmb b es tb i),
      (1 + relR (rsFull b) s (rsEmb b es tb i) j)^(-3:ℝ)
      = ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ finalBlockSet b es tb ∧ j ≠ rsEmb b es tb i),
        ((1 + ‖(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (rsEmb b es tb i)).1
            - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) j).1‖ / coreRadius b.δ N)⁻¹)^3 := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [rs_relR_full b hN, rs_pow_neg3 _ (div_nonneg (norm_nonneg _) hc.le)]
  have key : ∑ j ∈ Finset.univ.filter (fun j : Fin N => rsEmb b es tb i ≠ j),
        (1 + relR (rsFull b) s (rsEmb b es tb i) j)^(-3:ℝ)
      - ∑ j' ∈ Finset.univ.filter (fun j' : Fin (finalBlockSet b es tb).card => i ≠ j'),
        (1 + relR (rsFull b) s (rsEmb b es tb i) (rsEmb b es tb j'))^(-3:ℝ)
      ≤ Cocc * (logScale N)^4 := by
    have hsplit := rs_split (rsEmb b es tb) i
      (fun j : Fin N => (1 + relR (rsFull b) s (rsEmb b es tb i) j)^(-3:ℝ))
    rw [hsplit, add_sub_cancel_left, hset, hconv]
    exact h7
  simp only [localCountM, scaledR, div_one]
  exact key

lemma rs_relR_cont {N : ℕ} (b : PhysicalBlock N) (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (e j : Fin N) : Continuous (fun u : ℝ => relR (rsFull b) u e j) := by
  have hx := (rs_full_continuous b hN hg).1
  have hxe : Continuous (fun u : ℝ => (rsFull b).x u e) := (continuous_apply e).comp hx
  have hxj : Continuous (fun u : ℝ => (rsFull b).x u j) := (continuous_apply j).comp hx
  exact (hxe.sub hxj).norm

lemma rs_dimForce_cont (p : StressParams) {f : ℝ → ℝ} (hf : Continuous f) (hpos : ∀ u, 0 < f u) :
    Continuous (fun u => dimForce p (f u)) := by
  have hg : ∀ r : ℝ, ProfileFamily.g p.N p.sigma r = min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)) :=
    fun _ => rfl
  unfold dimForce
  simp only [hg]
  exact continuous_const.mul (Continuous.min (hf.rpow_const (fun u => Or.inl (hpos u).ne'))
    (hf.rpow_const (fun u => Or.inl (hpos u).ne')))

lemma rs_relN_cont {N : ℕ} (b : PhysicalBlock N) (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (e j : Fin N) (hne : e ≠ j) : Continuous (fun u : ℝ => relN (rsFull b) u e j) := by
  have hx := (rs_full_continuous b hN hg).1
  have hxe : Continuous (fun u : ℝ => (rsFull b).x u e) := (continuous_apply e).comp hx
  have hxj : Continuous (fun u : ℝ => (rsFull b).x u j) := (continuous_apply j).comp hx
  have hpos : ∀ u, 0 < relR (rsFull b) u e j := fun u => rs_full_distinct b hN hg u e j hne
  exact ((rs_relR_cont b hN hg e j).inv₀ (fun u => (hpos u).ne')).smul (hxe.sub hxj)

/-- The exterior force on a selected label is continuous in time. -/
lemma rs_sel_f_cont {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 2 ≤ N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (t B : ℝ) (i : Fin (finalBlockSet b es t).card) :
    Continuous (fun u => (rsSel b es t B).f u i) := by
  show Continuous (fun u => ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range (rsEmb b es t)),
    dimForce (rsParams b t B) (relR (rsFull b) u (rsEmb b es t i) j) •
      relN (rsFull b) u (rsEmb b es t i) j)
  refine continuous_finsetSum _ (fun j hj => ?_)
  have hne : rsEmb b es t i ≠ j := by
    intro h
    rw [Finset.mem_filter] at hj
    apply hj.2
    rw [← h]
    exact ⟨i, rfl⟩
  have hpos : ∀ u, 0 < relR (rsFull b) u (rsEmb b es t i) j :=
    fun u => rs_full_distinct b hN hg u _ _ hne
  exact (rs_dimForce_cont (rsParams b t B) (rs_relR_cont b hN hg (rsEmb b es t i) j) hpos).smul
    (rs_relN_cont b hN hg _ _ hne)

lemma rs_dimAccel_sel {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t B u : ℝ)
    (i : Fin (finalBlockSet b es t).card) :
    dimAccel (rsParams b t B) (rsSel b es t B) u i
      = dimAccel (rsParams b t B) (rsFull b) u (rsEmb b es t i) := by
  unfold dimAccel
  have hf : (rsFull b).f u (rsEmb b es t i) = 0 := rfl
  rw [hf, add_zero]
  rw [rs_split (rsEmb b es t) i (fun j => dimForce (rsParams b t B)
    (relR (rsFull b) u (rsEmb b es t i) j) • relN (rsFull b) u (rsEmb b es t i) j)]
  rfl

lemma rs_sel_vel {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 2 ≤ N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ : 0 < b.σ) (hσ' : b.σ < 1) (t B : ℝ) (ht : 0 ≤ t)
    (i : Fin (finalBlockSet b es t).card) (s : ℝ) (hs : s ∈ Icc 0 (rsParams b t B).T) :
    (rsSel b es t B).v s i = (rsSel b es t B).v 0 i
      + ∫ u in Icc 0 s, dimAccel (rsParams b t B) (rsSel b es t B) u i := by
  have h := (((rs_full_valid b es hN hg hσ hσ' t B ht).2 s hs).2.1 (rsEmb b es t i)).2.2
  simp only [rs_dimAccel_sel]
  exact h

lemma rs_sel_pos_ode {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 2 ≤ N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ : 0 < b.σ) (hσ' : b.σ < 1) (t B : ℝ) (ht : 0 ≤ t)
    (i : Fin (finalBlockSet b es t).card) (s : ℝ) (hs : s ∈ Icc 0 (rsParams b t B).T) :
    HasDerivWithinAt (fun u => (rsSel b es t B).x u i) ((rsSel b es t B).v s i) (Icc 0 (rsParams b t B).T) s :=
  (((rs_full_valid b es hN hg hσ hσ' t B ht).2 s hs).2.1 (rsEmb b es t i)).2.1

/-- The norm of a dimensionless pair force is the physical pair force times `core/W²`. -/
lemma rs_force_norm {N : ℕ} (b : PhysicalBlock N) (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (t B s : ℝ) (e j : Fin N) (hne : e ≠ j) :
    ‖dimForce (rsParams b t B) (relR (rsFull b) s e j) • relN (rsFull b) s e j‖
      = (coreRadius b.δ N/(bumpW b.δ N)^2)
          * physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) e j := by
  have hc := rs_core_pos b.δ N hN
  have hW := rs_bump_pos b.δ N hN
  have hX : (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) e).1
      - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) j).1 ≠ 0 :=
    sub_ne_zero.mpr ((blockPath_regular b hg).2.1 _ e j hne)
  have hterm : dimForce (rsParams b t B)
      (‖(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) e).1
          - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) j).1‖ / coreRadius b.δ N) •
      (‖(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) e).1
          - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) j).1‖⁻¹ •
        ((blockPath b (coreRadius b.δ N*s/bumpW b.δ N) e).1
          - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) j).1))
      = ((coreRadius b.δ N/(bumpW b.δ N)^2) * charge N) •
        coreForce (coreRadius b.δ N) b.σ ((blockPath b (coreRadius b.δ N*s/bumpW b.δ N) e).1
          - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) j).1) :=
    rs_term b.δ b.σ (rsParams b t B) hN rfl hσ hσ' rfl _ hX
  rw [rs_relR_full b hN s e j, rs_relN_full b hN s e j, hterm, norm_smul]
  have hch : 0 ≤ charge N := by unfold charge; positivity
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hc.le (sq_nonneg _)) hch)]
  unfold physicalPairForce
  ring

/-- Change of variables from the dimensionless time `s ∈ [0, p.T]` to the physical time `u ∈ [0, t]`. -/
lemma rs_cov {N : ℕ} (b : PhysicalBlock N) (hN : 2 ≤ N) (t B : ℝ) (ht : 0 ≤ t) (G : ℝ → ℝ) :
    ∫ s in Icc 0 (rsParams b t B).T, G (coreRadius b.δ N*s/bumpW b.δ N)
      = (bumpW b.δ N/coreRadius b.δ N) * ∫ u in Icc 0 t, G u := by
  have hc := rs_core_pos b.δ N hN
  have hW := rs_bump_pos b.δ N hN
  have hT0 : 0 ≤ (rsParams b t B).T := div_nonneg (mul_nonneg ht hW.le) hc.le
  have hκ : coreRadius b.δ N / bumpW b.δ N ≠ 0 := (div_pos hc hW).ne'
  have hκT : coreRadius b.δ N / bumpW b.δ N * (rsParams b t B).T = t := by
    show coreRadius b.δ N / bumpW b.δ N * (t*bumpW b.δ N/coreRadius b.δ N) = t
    field_simp
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT0,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  simp_rw [show ∀ s : ℝ, coreRadius b.δ N*s/bumpW b.δ N = coreRadius b.δ N / bumpW b.δ N * s from
    fun s => by ring]
  rw [intervalIntegral.integral_comp_mul_left G hκ, mul_zero, hκT, smul_eq_mul, inv_div]

lemma rs_rpow_le_four {x y : ℝ} (hx : 1 ≤ x) (hy : y ≤ 4) : x^y ≤ x^(4:ℕ) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx hy
  rwa [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h

lemma rs_rpow_le_one {x y : ℝ} (hx : 1 ≤ x) (hy : y ≤ 1) : x^y ≤ x := by
  have h := Real.rpow_le_rpow_of_exponent_le hx hy
  rwa [Real.rpow_one] at h

lemma rs_Winv {N : ℕ} (b : PhysicalBlock N) : (bumpW b.δ N)⁻¹ = (N:ℝ)^(1/12+b.δ/100) := by
  unfold bumpW
  rw [← Real.rpow_neg (Nat.cast_nonneg N)]
  congr 1
  ring

lemma rs_cinv {N : ℕ} (b : PhysicalBlock N) : (coreRadius b.δ N)⁻¹ = (N:ℝ)^(2/3-b.δ) := by
  unfold coreRadius
  rw [← Real.rpow_neg (Nat.cast_nonneg N)]
  congr 1
  ring

/-- The polynomial size bound on the rescaled selected paths (the `polyBound` field of `StressData`). -/
lemma rs_polyBound {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 2 ≤ N)
    (hδ0 : 0 < b.δ) (hδ1 : b.δ ≤ 1/100) (hC : 0 < b.Cstar) (hbig : b.Cstar + 5 ≤ (N:ℝ))
    (hvel : ∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3)
    (t B : ℝ) (ht : t ∈ Icc 0 b.len) (hlen : b.len ≤ blockH N)
    (s : ℝ) (hs : s ∈ Icc 0 (rsParams b t B).T)
    (i j : Fin (finalBlockSet b es t).card) :
    ((rsParams b t B).k:ℝ) + (rsParams b t B).T + ‖(rsSel b es t B).v s i‖
      + relR (rsSel b es t B) s i j ≤ (N:ℝ)^(5:ℝ) := by
  have hc := rs_core_pos b.δ N hN
  have hW := rs_bump_pos b.δ N hN
  set x : ℝ := (N:ℝ) with hxdef
  have hx2 : (2:ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hN
  have hx1 : 1 ≤ x := by linarith
  have hu : coreRadius b.δ N*s/bumpW b.δ N ∈ Icc 0 b.len := by
    refine ⟨div_nonneg (mul_nonneg hc.le hs.1) hW.le, ?_⟩
    have hsT : s ≤ t*bumpW b.δ N/coreRadius b.δ N := hs.2
    have hle : coreRadius b.δ N*s/bumpW b.δ N ≤ t := by
      rw [div_le_iff₀ hW]
      have h1 : coreRadius b.δ N*s ≤ coreRadius b.δ N*(t*bumpW b.δ N/coreRadius b.δ N) :=
        mul_le_mul_of_nonneg_left hsT hc.le
      have h2 : coreRadius b.δ N*(t*bumpW b.δ N/coreRadius b.δ N) = t*bumpW b.δ N := by
        field_simp
      linarith
    linarith [ht.2]
  have hWinv : (bumpW b.δ N)⁻¹ ≤ x := by
    rw [rs_Winv b]; exact rs_rpow_le_one hx1 (by linarith)
  have hcinv : (coreRadius b.δ N)⁻¹ ≤ x := by
    rw [rs_cinv b]; exact rs_rpow_le_one hx1 (by linarith)
  have hx4 : x ≤ x^(4:ℕ) := by
    calc x = x^(1:ℕ) := (pow_one x).symm
      _ ≤ x^(4:ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have hv : ‖(rsSel b es t B).v s i‖ ≤ x^(4:ℕ) := by
    change ‖(bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (rsEmb b es t i)).2‖ ≤ x^(4:ℕ)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW.le)]
    have hvb : ‖(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (rsEmb b es t i)).2‖ ≤ x^(3:ℕ) := by
      have := hvel _ hu (rsEmb b es t i)
      have h0 := norm_nonneg (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (rsEmb b es t i)).1
      linarith
    calc (bumpW b.δ N)⁻¹ * ‖(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (rsEmb b es t i)).2‖
        ≤ x * x^(3:ℕ) := mul_le_mul hWinv hvb (norm_nonneg _) (by linarith)
      _ = x^(4:ℕ) := by ring
  have hr : relR (rsSel b es t B) s i j ≤ 2 * x^(4:ℕ) := by
    change relR (rsFull b) s (rsEmb b es t i) (rsEmb b es t j) ≤ 2 * x^(4:ℕ)
    rw [rs_relR_full b hN]
    have hp : ∀ k : Fin N, ‖(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) k).1‖ ≤ x^(3:ℕ) := by
      intro k
      have := hvel _ hu k
      have h0 := norm_nonneg (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) k).2
      linarith
    have hX : ‖(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (rsEmb b es t i)).1
        - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (rsEmb b es t j)).1‖ ≤ 2 * x^(3:ℕ) := by
      have := norm_sub_le (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (rsEmb b es t i)).1
        (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (rsEmb b es t j)).1
      linarith [hp (rsEmb b es t i), hp (rsEmb b es t j)]
    rw [div_eq_mul_inv]
    calc ‖(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (rsEmb b es t i)).1
          - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (rsEmb b es t j)).1‖ * (coreRadius b.δ N)⁻¹
        ≤ (2 * x^(3:ℕ)) * x := mul_le_mul hX hcinv (inv_nonneg.mpr hc.le) (by positivity)
      _ = 2 * x^(4:ℕ) := by ring
  have hk : ((blockBudget b : ℕ) : ℝ) ≤ b.Cstar * x + 1 := by
    have hlik : likelihoodScale b.δ N = x^(1/6-b.δ/8) := rfl
    have hr0 : 0 ≤ b.Cstar * likelihoodScale b.δ N := by
      rw [hlik]
      have := Real.rpow_nonneg (show (0:ℝ) ≤ x by linarith) (1/6-b.δ/8)
      positivity
    have hceil := Nat.ceil_lt_add_one hr0
    have hlx : likelihoodScale b.δ N ≤ x := by
      rw [hlik]; exact rs_rpow_le_one hx1 (by linarith)
    have : b.Cstar * likelihoodScale b.δ N ≤ b.Cstar * x := mul_le_mul_of_nonneg_left hlx hC.le
    unfold blockBudget
    linarith
  have hT : (rsParams b t B).T ≤ x^(4:ℕ) := by
    have hTle : (rsParams b t B).T ≤ localTime b.δ N := by
      show t*bumpW b.δ N/coreRadius b.δ N ≤ blockH N * bumpW b.δ N / coreRadius b.δ N
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans ht.2 hlen) hW.le) hc.le
    have hl := rs_localTime_le b.δ N (by omega) hδ0.le
    have h5 : (N:ℝ)^(5/12:ℝ) ≤ x^(4:ℕ) := rs_rpow_le_four hx1 (by norm_num)
    linarith
  have hfin : x^(5:ℝ) = x * x^(4:ℕ) := by
    rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [hfin]
  have hCk : b.Cstar * x ≤ b.Cstar * x^(4:ℕ) := mul_le_mul_of_nonneg_left hx4 hC.le
  have h1' : (1:ℝ) ≤ x^(4:ℕ) := le_trans hx1 hx4
  have hfin2 : (b.Cstar + 5) * x^(4:ℕ) ≤ x * x^(4:ℕ) :=
    mul_le_mul_of_nonneg_right hbig (by positivity)
  have hcast : (((rsParams b t B).k : ℕ) : ℝ) = ((blockBudget b : ℕ) : ℝ) := rfl
  rw [hcast]
  nlinarith

lemma rs_physPF_cont {N : ℕ} (b : PhysicalBlock N) (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (i j : Fin N) :
    Continuous (fun u : ℝ => physicalPairForce b.δ b.σ (blockPath b u) i j) := by
  have hγ := (blockPath_regular b hg).1
  have hx : Continuous (fun u : ℝ => (blockPath b u i).1 - (blockPath b u j).1) :=
    (continuous_fst.comp ((continuous_apply i).comp hγ)).sub
      (continuous_fst.comp ((continuous_apply j).comp hγ))
  unfold physicalPairForce
  exact continuous_const.mul (continuous_norm.comp
    ((coreForce_bound (rs_core_pos b.δ N hN) hσ hσ').1.comp hx))

/-- The physical exterior density on the final set. -/
noncomputable def rsPfin {N : ℕ} (b : PhysicalBlock N) (F : Finset (Fin N)) (u : ℝ) : ℝ :=
  ∑ i ∈ F, ∑ j ∈ Finset.univ.filter (fun j => j ∉ F), physicalPairForce b.δ b.σ (blockPath b u) i j

lemma rs_pfin_cont {N : ℕ} (b : PhysicalBlock N) (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (F : Finset (Fin N)) : Continuous (rsPfin b F) := by
  unfold rsPfin
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _
    (fun j _ => rs_physPF_cont b hN hg hσ hσ' i j))

lemma rs_range_sum {n N : ℕ} (e : Fin n ↪ Fin N) (F : Finset (Fin N)) (hF : Set.range e = (F : Set (Fin N)))
    {M : Type*} [AddCommMonoid M] (g : Fin N → M) :
    ∑ i' : Fin n, g (e i') = ∑ i ∈ F, g i := by
  have hmem : ∀ j : Fin N, j ∈ F ↔ j ∈ Set.range e := fun j => by
    rw [hF, Finset.mem_coe]
  have himg : Finset.univ.image e = F := by
    ext j
    rw [hmem j]
    simp [Set.mem_range, Finset.mem_image]
  rw [← himg, Finset.sum_image (fun x _ y _ h => e.injective h)]

/-- Pointwise bound of the selected exterior force by the physical exterior density. -/
lemma rs_ext_pointwise {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 2 ≤ N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ : 0 < b.σ) (hσ' : b.σ < 1) (t B s : ℝ) :
    ∑ i' : Fin (finalBlockSet b es t).card, ‖(rsSel b es t B).f s i'‖
      ≤ (coreRadius b.δ N/(bumpW b.δ N)^2) * rsPfin b (finalBlockSet b es t)
          (coreRadius b.δ N*s/bumpW b.δ N) := by
  have hr : Set.range (rsEmb b es t) = (finalBlockSet b es t : Set (Fin N)) :=
    Finset.range_orderEmbOfFin _ _
  have h1 : ∀ i' : Fin (finalBlockSet b es t).card,
      ‖(rsSel b es t B).f s i'‖ ≤ ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range (rsEmb b es t)),
        (coreRadius b.δ N/(bumpW b.δ N)^2)
          * physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) (rsEmb b es t i') j := by
    intro i'
    show ‖∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range (rsEmb b es t)),
      dimForce (rsParams b t B) (relR (rsFull b) s (rsEmb b es t i') j) •
        relN (rsFull b) s (rsEmb b es t i') j‖ ≤ _
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j hj => ?_))
    have hne : rsEmb b es t i' ≠ j := by
      intro h
      rw [Finset.mem_filter] at hj
      apply hj.2
      rw [← h]
      exact ⟨i', rfl⟩
    exact le_of_eq (rs_force_norm b hN hg hσ hσ' t B s _ j hne)
  calc ∑ i' : Fin (finalBlockSet b es t).card, ‖(rsSel b es t B).f s i'‖
      ≤ ∑ i' : Fin (finalBlockSet b es t).card, ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range (rsEmb b es t)),
        (coreRadius b.δ N/(bumpW b.δ N)^2)
          * physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) (rsEmb b es t i') j :=
        Finset.sum_le_sum (fun i' _ => h1 i')
    _ = (coreRadius b.δ N/(bumpW b.δ N)^2) * ∑ i' : Fin (finalBlockSet b es t).card,
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range (rsEmb b es t)),
          physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) (rsEmb b es t i') j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i' _ => ?_)
        rw [Finset.mul_sum]
    _ = (coreRadius b.δ N/(bumpW b.δ N)^2) * ∑ i ∈ finalBlockSet b es t,
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range (rsEmb b es t)),
          physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) i j := by
        rw [rs_range_sum (rsEmb b es t) (finalBlockSet b es t) hr
          (fun i => ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range (rsEmb b es t)),
            physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) i j)]
    _ = (coreRadius b.δ N/(bumpW b.δ N)^2) * rsPfin b (finalBlockSet b es t)
          (coreRadius b.δ N*s/bumpW b.δ N) := by
        unfold rsPfin
        congr 1
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr ?_ (fun _ _ => rfl))
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr, Finset.mem_coe]

/-- The integral of the selected exterior force, bounded by the physical exterior of the final set. -/
lemma rs_ext_sum_le {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 2 ≤ N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ : 0 < b.σ) (hσ' : b.σ < 1) (t B : ℝ) (ht : 0 ≤ t) :
    ∫ s in Icc 0 (rsParams b t B).T, ∑ i' : Fin (finalBlockSet b es t).card, ‖(rsSel b es t B).f s i'‖
      ≤ (bumpW b.δ N)⁻¹ * blockExterior b es t := by
  have hc := rs_core_pos b.δ N hN
  have hW := rs_bump_pos b.δ N hN
  have hLcont : Continuous (fun s : ℝ => ∑ i' : Fin (finalBlockSet b es t).card,
      ‖(rsSel b es t B).f s i'‖) :=
    continuous_finsetSum _ (fun i' _ => (rs_sel_f_cont b es hN hg t B i').norm)
  have hRcont : Continuous (fun s : ℝ => (coreRadius b.δ N/(bumpW b.δ N)^2)
      * rsPfin b (finalBlockSet b es t) (coreRadius b.δ N*s/bumpW b.δ N)) :=
    continuous_const.mul ((rs_pfin_cont b hN hg hσ hσ' _).comp
      ((continuous_const.mul continuous_id).div_const _))
  have hLint : IntegrableOn (fun s : ℝ => ∑ i' : Fin (finalBlockSet b es t).card,
      ‖(rsSel b es t B).f s i'‖) (Icc 0 (rsParams b t B).T) volume := hLcont.integrableOn_Icc
  have hRint : IntegrableOn (fun s : ℝ => (coreRadius b.δ N/(bumpW b.δ N)^2)
      * rsPfin b (finalBlockSet b es t) (coreRadius b.δ N*s/bumpW b.δ N)) (Icc 0 (rsParams b t B).T) volume :=
    hRcont.integrableOn_Icc
  have hmono := setIntegral_mono_on hLint hRint measurableSet_Icc
    (fun s _ => rs_ext_pointwise b es hN hg hσ hσ' t B s)
  have hbound : ∫ s in Icc 0 (rsParams b t B).T, (coreRadius b.δ N/(bumpW b.δ N)^2)
      * rsPfin b (finalBlockSet b es t) (coreRadius b.δ N*s/bumpW b.δ N)
      = (coreRadius b.δ N/(bumpW b.δ N)^2) * ((bumpW b.δ N/coreRadius b.δ N)
          * ∫ u in Icc 0 t, rsPfin b (finalBlockSet b es t) u) := by
    rw [MeasureTheory.integral_const_mul, rs_cov b hN t B ht (rsPfin b (finalBlockSet b es t))]
  have hphys : rsPfin b (finalBlockSet b es t) = fun u => ∑ i ∈ finalBlockSet b es t, ∑ j ∈ Finset.univ.filter (fun j => j ∉ finalBlockSet b es t), physicalPairForce b.δ b.σ (blockPath b u) i j := rfl
  have hpe : physicalExterior b.δ b.σ (blockPath b) (fun _ => finalBlockSet b es t) 0 t
      = ∫ u in Icc 0 t, rsPfin b (finalBlockSet b es t) u := rfl
  have hpe_le : physicalExterior b.δ b.σ (blockPath b) (fun _ => finalBlockSet b es t) 0 t
      ≤ blockExterior b es t := by
    unfold blockExterior
    have hnn : 0 ≤ physicalExterior b.δ b.σ (blockPath b) (blockActive b es) 0 t := by
      unfold physicalExterior
      refine setIntegral_nonneg measurableSet_Icc (fun u _ => ?_)
      refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
      unfold physicalPairForce
      exact mul_nonneg (by unfold charge; positivity) (norm_nonneg _)
    unfold finalBlockSet at *
    linarith
  calc ∫ s in Icc 0 (rsParams b t B).T, ∑ i' : Fin (finalBlockSet b es t).card, ‖(rsSel b es t B).f s i'‖
      ≤ ∫ s in Icc 0 (rsParams b t B).T, (coreRadius b.δ N/(bumpW b.δ N)^2)
          * rsPfin b (finalBlockSet b es t) (coreRadius b.δ N*s/bumpW b.δ N) := hmono
    _ = (coreRadius b.δ N/(bumpW b.δ N)^2) * ((bumpW b.δ N/coreRadius b.δ N)
          * ∫ u in Icc 0 t, rsPfin b (finalBlockSet b es t) u) := hbound
    _ = (bumpW b.δ N)⁻¹ * physicalExterior b.δ b.σ (blockPath b) (fun _ => finalBlockSet b es t) 0 t := by
        rw [hpe]
        field_simp
    _ ≤ (bumpW b.δ N)⁻¹ * blockExterior b es t :=
        mul_le_mul_of_nonneg_left hpe_le (inv_nonneg.mpr hW.le)

/-- Reindexing a sum over the labels whose image lies in `A`. -/
lemma rs_filter_range_sum {n N : ℕ} (e : Fin n ↪ Fin N) (A : Finset (Fin N))
    (hA : ∀ x ∈ A, x ∈ Set.range e) {M : Type*} [AddCommMonoid M] (g : Fin N → M) :
    ∑ i' ∈ Finset.univ.filter (fun i' => e i' ∈ A), g (e i') = ∑ x ∈ A, g x := by
  have himg : (Finset.univ.filter (fun i' => e i' ∈ A)).image e = A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i', hi', rfl⟩
      exact hi'
    · intro hx
      obtain ⟨i', rfl⟩ := hA x hx
      exact ⟨i', hx, rfl⟩
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (fun x _ y _ h => e.injective h)]

/-- The physical exterior density of the moving block set. -/
noncomputable def rsPint {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
    physicalPairForce b.δ b.σ (blockPath b u) i j

lemma sum_ite_split {N : ℕ} (A : Finset (Fin N)) (g : Fin N → Fin N → ℝ) :
    ∑ i ∈ A, ∑ j ∈ Finset.univ.filter (fun j => j ∉ A), g i j
      = ∑ i : Fin N, ∑ j : Fin N, (if i ∈ A ∧ j ∉ A then g i j else 0) := by
  have hL : ∀ i : Fin N, (∑ j : Fin N, if i ∈ A ∧ j ∉ A then g i j else 0)
      = if i ∈ A then ∑ j ∈ Finset.univ.filter (fun j => j ∉ A), g i j else 0 := by
    intro i
    by_cases hi : i ∈ A
    · simp only [hi, true_and, Finset.sum_filter]
      simp
    · simp [hi]
  simp only [hL]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Combinatorial core: the selected labels (not in `A`) and the exterior labels lie in `A`'s complement. -/
lemma rs_combo {n N : ℕ} (emb : Fin n ↪ Fin N) (A F : Finset (Fin N)) (hAF : A ⊆ F)
    (hr : Set.range emb = (F : Set (Fin N))) (S : Finset (Fin n)) (hS : ∀ j ∈ S, emb j ∉ A)
    (ψ : Fin N → ℝ) (hψ : ∀ x, 0 ≤ ψ x) :
    ∑ j ∈ S, ψ (emb j) + ∑ x ∈ Finset.univ.filter (fun x => x ∉ Set.range emb), ψ x
      ≤ ∑ x ∈ Finset.univ.filter (fun x => x ∉ A), ψ x := by
  have hdisj : Disjoint (S.image emb) (Finset.univ.filter (fun x => x ∉ Set.range emb)) := by
    refine Finset.disjoint_left.2 (fun x hx hx' => ?_)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_filter] at hx'
    exact hx'.2 ⟨j, rfl⟩
  rw [← Finset.sum_image (fun x _ y _ h => emb.injective h), ← Finset.sum_union hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hψ x)
  intro x hx
  rcases Finset.mem_union.1 hx with h | h
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hS j hj⟩
  · rw [Finset.mem_filter] at h ⊢
    refine ⟨Finset.mem_univ _, fun hxA => h.2 ?_⟩
    rw [hr]
    exact hAF hxA

/-- The growing integrand of one label is bounded by the physical exterior of its block. -/
lemma rs_growing_term {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 2 ≤ N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ : 0 < b.σ) (hσ' : b.σ < 1) (t B s : ℝ)
    (hu : coreRadius b.δ N*s/bumpW b.δ N ∈ Icc 0 t)
    (i' : Fin (finalBlockSet b es t).card)
    (hi : rsEmb b es t i' ∈ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N)) :
    ‖dimAccel (rsParams b t B) (rsSel b es t B) s i'
        - ∑ j ∈ (Finset.univ.filter (fun k : Fin (finalBlockSet b es t).card =>
            rsEmb b es t k ∈ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N))).filter (fun j => i' ≠ j),
          dimForce (rsParams b t B) (relR (rsSel b es t B) s i' j) • relN (rsSel b es t B) s i' j‖
      ≤ (coreRadius b.δ N/(bumpW b.δ N)^2)
          * ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N)),
            physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) (rsEmb b es t i') j := by
  set u := coreRadius b.δ N*s/bumpW b.δ N with hudef
  set A := blockActive b es u with hAdef
  set e := rsEmb b es t i' with hedef
  have hr : Set.range (rsEmb b es t) = (finalBlockSet b es t : Set (Fin N)) :=
    Finset.range_orderEmbOfFin _ _
  have hAF : A ⊆ finalBlockSet b es t := blockActive_mono b es hu.2
  -- the full-system force on the pair `(e, j)`
  set φ : Fin N → Pos := fun j => dimForce (rsParams b t B) (relR (rsFull b) s e j) • relN (rsFull b) s e j
    with hφdef
  have h1 : dimAccel (rsParams b t B) (rsSel b es t B) s i'
      = ∑ j ∈ Finset.univ.filter (fun j => e ≠ j), φ j := by
    rw [rs_dimAccel_sel]
    unfold dimAccel
    rw [show (rsFull b).f s e = 0 from rfl, add_zero]
  -- the selected sum over the moving labels
  set X := Finset.univ.filter (fun j : Fin (finalBlockSet b es t).card => i' ≠ j) with hXdef
  set Y := (Finset.univ.filter (fun k : Fin (finalBlockSet b es t).card =>
            rsEmb b es t k ∈ blockActive b es u)).filter (fun j => i' ≠ j) with hYdef
  have hYX : Y ⊆ X := by
    intro x hx
    rw [hYdef, Finset.mem_filter] at hx
    rw [hXdef]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩
  have hsel : ∑ j ∈ Y, dimForce (rsParams b t B) (relR (rsSel b es t B) s i' j) • relN (rsSel b es t B) s i' j
      = ∑ j ∈ Y, φ (rsEmb b es t j) := rfl
  have hsplit := rs_split (rsEmb b es t) i' (fun j => φ j)
  have hsd := Finset.sum_sdiff hYX (f := fun j : Fin (finalBlockSet b es t).card => φ (rsEmb b es t j))
  have hdiff : dimAccel (rsParams b t B) (rsSel b es t B) s i'
        - ∑ j ∈ Y, dimForce (rsParams b t B) (relR (rsSel b es t B) s i' j) • relN (rsSel b es t B) s i' j
      = ∑ j ∈ X \ Y, φ (rsEmb b es t j)
        + ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range (rsEmb b es t)), φ j := by
    rw [hsel, h1, hsplit, ← hsd]
    abel
  rw [hdiff]
  have hX0 : ∀ j ∈ X \ Y, rsEmb b es t j ≠ e := by
    intro j hj hje
    rw [Finset.mem_sdiff, hXdef, Finset.mem_filter] at hj
    apply hj.1.2
    exact (rsEmb b es t).injective hje |>.symm
  have hExt : ∀ j ∈ Finset.univ.filter (fun j => j ∉ Set.range (rsEmb b es t)), e ≠ j := by
    intro j hj hej
    rw [Finset.mem_filter] at hj
    exact hj.2 (by rw [← hej]; exact ⟨i', rfl⟩)
  have hS : ∀ j ∈ X \ Y, rsEmb b es t j ∉ A := by
    intro j hj hjA
    rw [Finset.mem_sdiff] at hj
    apply hj.2
    rw [hYdef, Finset.mem_filter]
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hjA⟩, (Finset.mem_filter.1 hj.1).2⟩
  have hcomb := rs_combo (rsEmb b es t) A (finalBlockSet b es t) hAF hr (X \ Y) hS
    (fun x => physicalPairForce b.δ b.σ (blockPath b u) e x)
    (fun x => mul_nonneg (by unfold charge; positivity) (norm_nonneg _))
  have hnorm : ‖∑ j ∈ X \ Y, φ (rsEmb b es t j)
        + ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range (rsEmb b es t)), φ j‖
      ≤ ∑ j ∈ X \ Y, (coreRadius b.δ N/(bumpW b.δ N)^2)
            * physicalPairForce b.δ b.σ (blockPath b u) e (rsEmb b es t j)
        + ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range (rsEmb b es t)),
            (coreRadius b.δ N/(bumpW b.δ N)^2) * physicalPairForce b.δ b.σ (blockPath b u) e j := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj => ?_))
      exact le_of_eq (rs_force_norm b hN hg hσ hσ' t B s e _ (hX0 j hj).symm)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj => ?_))
      exact le_of_eq (rs_force_norm b hN hg hσ hσ' t B s e _ (hExt j hj))
  have hcpos : 0 ≤ coreRadius b.δ N/(bumpW b.δ N)^2 :=
    (div_pos (rs_core_pos b.δ N hN) (sq_pos_of_pos (rs_bump_pos b.δ N hN))).le
  refine hnorm.trans (Eq.trans_le ?_ (mul_le_mul_of_nonneg_left hcomb hcpos))
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]

/-- The physical exterior of the block (with the block set) is at most the block exterior. -/
lemma rs_pe_le_blockExterior {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) :
    physicalExterior b.δ b.σ (blockPath b) (blockActive b es) 0 t ≤ blockExterior b es t := by
  unfold blockExterior
  have hnn : 0 ≤ physicalExterior b.δ b.σ (blockPath b) (fun _ => finalBlockSet b es t) 0 t := by
    unfold physicalExterior
    refine setIntegral_nonneg measurableSet_Icc (fun u _ => ?_)
    refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
    unfold physicalPairForce
    exact mul_nonneg (by unfold charge; positivity) (norm_nonneg _)
  linarith

/-- The pointwise growing bound: the sum over the moving block labels. -/
lemma rs_growing_pointwise {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 2 ≤ N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ : 0 < b.σ) (hσ' : b.σ < 1) (t B s : ℝ)
    (hu : coreRadius b.δ N*s/bumpW b.δ N ∈ Icc 0 t) :
    ∑ i' ∈ Finset.univ.filter (fun k : Fin (finalBlockSet b es t).card =>
        rsEmb b es t k ∈ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N)),
      ‖dimAccel (rsParams b t B) (rsSel b es t B) s i'
        - ∑ j ∈ (Finset.univ.filter (fun k : Fin (finalBlockSet b es t).card =>
            rsEmb b es t k ∈ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N))).filter (fun j => i' ≠ j),
          dimForce (rsParams b t B) (relR (rsSel b es t B) s i' j) • relN (rsSel b es t B) s i' j‖
      ≤ (coreRadius b.δ N/(bumpW b.δ N)^2) * rsPint b es (coreRadius b.δ N*s/bumpW b.δ N) := by
  have hr : Set.range (rsEmb b es t) = (finalBlockSet b es t : Set (Fin N)) :=
    Finset.range_orderEmbOfFin _ _
  have hA : ∀ x ∈ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N), x ∈ Set.range (rsEmb b es t) := by
    intro x hx
    rw [hr]
    exact blockActive_mono b es hu.2 hx
  calc _ ≤ ∑ i' ∈ Finset.univ.filter (fun k : Fin (finalBlockSet b es t).card =>
          rsEmb b es t k ∈ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N)),
        (coreRadius b.δ N/(bumpW b.δ N)^2)
          * ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N)),
            physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) (rsEmb b es t i') j :=
        Finset.sum_le_sum (fun i' hi' =>
          rs_growing_term b es hN hg hσ hσ' t B s hu i' (Finset.mem_filter.1 hi').2)
    _ = (coreRadius b.δ N/(bumpW b.δ N)^2) * ∑ i' ∈ Finset.univ.filter (fun k : Fin (finalBlockSet b es t).card =>
          rsEmb b es t k ∈ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N)),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N)),
          physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) (rsEmb b es t i') j :=
        (Finset.mul_sum _ _ _).symm
    _ = (coreRadius b.δ N/(bumpW b.δ N)^2) * ∑ x ∈ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N)),
          physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) x j := by
        congr 1
        exact rs_filter_range_sum (rsEmb b es t) _ hA (fun x => ∑ j ∈ Finset.univ.filter
          (fun j => j ∉ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N)),
            physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) x j)
    _ = _ := rfl

/-- Integrability of the physical exterior density along the rescaled time. -/
lemma rs_rsPint_integrable {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : PrefixTrace b es)
    (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ : 0 < b.σ) (hσ' : b.σ < 1) (a c : ℝ) :
    IntegrableOn (fun s => rsPint b es (coreRadius b.δ N*s/bumpW b.δ N)) (Icc a c) := by
  classical
  obtain ⟨hmeas, _⟩ := blockActive_monotone_measurable b es hes
  have hφ : Measurable (fun s : ℝ => coreRadius b.δ N*s/bumpW b.δ N) :=
    (measurable_const.mul measurable_id).div_const _
  have hform : (fun s => rsPint b es (coreRadius b.δ N*s/bumpW b.δ N))
      = fun s => ∑ i : Fin N, ∑ j : Fin N,
          (if i ∈ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N) ∧
              j ∉ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N)
            then physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) i j else 0) := by
    funext s
    unfold rsPint
    exact sum_ite_split _ _
  rw [hform]
  have hterm : ∀ i j : Fin N, IntegrableOn (fun s => if (i ∈ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N) ∧
      j ∉ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N))
      then physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) i j else 0) (Icc a c) := by
    intro i j
    have hS : MeasurableSet {s : ℝ | i ∈ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N) ∧
        j ∉ blockActive b es (coreRadius b.δ N*s/bumpW b.δ N)} :=
      ((hmeas i).preimage hφ).inter (((hmeas j).preimage hφ).compl)
    have hf : Continuous (fun s : ℝ => physicalPairForce b.δ b.σ
        (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) i j) :=
      (rs_physPF_cont b hN hg hσ hσ' i j).comp ((continuous_const.mul continuous_id).div_const _)
    have hfi : IntegrableOn (fun s : ℝ => physicalPairForce b.δ b.σ
        (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) i j) (Icc a c) volume := hf.integrableOn_Icc
    have hind := hfi.indicator hS
    convert hind using 1
    funext s
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))

lemma rs_u_mem {N : ℕ} (b : PhysicalBlock N) (hN : 2 ≤ N) (t B s : ℝ) (ht : 0 ≤ t)
    (hs : s ∈ Icc 0 (rsParams b t B).T) : coreRadius b.δ N*s/bumpW b.δ N ∈ Icc 0 t := by
  have hc := rs_core_pos b.δ N hN
  have hW := rs_bump_pos b.δ N hN
  refine ⟨div_nonneg (mul_nonneg hc.le hs.1) hW.le, ?_⟩
  have hsT : s ≤ t*bumpW b.δ N/coreRadius b.δ N := hs.2
  rw [div_le_iff₀ hW]
  have h1 : coreRadius b.δ N*s ≤ coreRadius b.δ N*(t*bumpW b.δ N/coreRadius b.δ N) :=
    mul_le_mul_of_nonneg_left hsT hc.le
  have h2 : coreRadius b.δ N*(t*bumpW b.δ N/coreRadius b.δ N) = t*bumpW b.δ N := by
    field_simp
  linarith

/-- The growing exterior of the selected system is at most `W⁻¹` times the block exterior. -/
theorem rs_growing_le {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : PrefixTrace b es)
    (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    (t B : ℝ) (ht : 0 ≤ t) :
    growingExterior (rsParams b t B) (rsSel b es t B)
      (fun u => Finset.univ.filter (fun i : Fin (finalBlockSet b es t).card =>
        rsEmb b es t i ∈ blockActive b es (coreRadius b.δ N*u/bumpW b.δ N)))
      ≤ (bumpW b.δ N)⁻¹ * blockExterior b es t := by
  have hc := rs_core_pos b.δ N hN
  have hW := rs_bump_pos b.δ N hN
  unfold growingExterior
  have hRint : IntegrableOn (fun s => (coreRadius b.δ N/(bumpW b.δ N)^2)
      * rsPint b es (coreRadius b.δ N*s/bumpW b.δ N)) (Icc 0 (rsParams b t B).T) volume :=
    Integrable.const_mul (rs_rsPint_integrable b es hes hN hg hσ hσ' 0 (rsParams b t B).T) _
  calc _ ≤ ∫ s in Icc 0 (rsParams b t B).T, (coreRadius b.δ N/(bumpW b.δ N)^2)
          * rsPint b es (coreRadius b.δ N*s/bumpW b.δ N) := by
        refine integral_mono_of_nonneg (ae_of_all _ (fun s => ?_)) hRint
          ((ae_restrict_mem measurableSet_Icc).mono (fun s hs =>
            rs_growing_pointwise b es hN hg hσ hσ' t B s (rs_u_mem b hN t B s ht hs)))
        exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    _ = (coreRadius b.δ N/(bumpW b.δ N)^2) * ∫ s in Icc 0 (rsParams b t B).T,
          rsPint b es (coreRadius b.δ N*s/bumpW b.δ N) := integral_const_mul _ _
    _ = (coreRadius b.δ N/(bumpW b.δ N)^2) * ((bumpW b.δ N/coreRadius b.δ N)
          * ∫ u in Icc 0 t, rsPint b es u) := by
        rw [rs_cov b hN t B ht (rsPint b es)]
    _ = (bumpW b.δ N)⁻¹ * physicalExterior b.δ b.σ (blockPath b) (blockActive b es) 0 t := by
        have hc' : coreRadius b.δ N ≠ 0 := hc.ne'
        have hW' : bumpW b.δ N ≠ 0 := hW.ne'
        show _ = (bumpW b.δ N)⁻¹ * ∫ u in Icc 0 t, rsPint b es u
        field_simp
    _ ≤ (bumpW b.δ N)⁻¹ * blockExterior b es t :=
        mul_le_mul_of_nonneg_left (rs_pe_le_blockExterior b es t) (inv_nonneg.mpr hW.le)

/-- The ratio `blockH / bumpW` is at most `N^(-1/13)`. -/
lemma rs_HW_le (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1/100) (N : ℕ) (hN : 1 ≤ N) :
    blockH N / bumpW δ N ≤ (N:ℝ)^(-1/13:ℝ) := by
  have hN0 : 0 < N := hN
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hxpos : (0:ℝ) < N := by linarith
  rw [rs_blockH_eq N hN0]
  unfold bumpW
  rw [← Real.rpow_sub hxpos]
  apply Real.rpow_le_rpow_of_exponent_le hx
  linarith

/-- Once `N ≥ (Cext+1)^13`, `Cext · N^(-1/13) ≤ 1`. -/
lemma rs_cext_bound (Cext : ℝ) (hC : 0 ≤ Cext) (N : ℕ) (hN : (Cext+1)^13 ≤ (N:ℝ)) :
    Cext * (N:ℝ)^(-1/13:ℝ) ≤ 1 := by
  have h1 : Cext + 1 ≤ (N:ℝ)^(1/13:ℝ) := by
    calc Cext + 1 = ((Cext+1)^(13:ℕ))^(1/13:ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
      _ ≤ (N:ℝ)^(1/13:ℝ) := Real.rpow_le_rpow (by positivity) hN (by norm_num)
  have hpos : (0:ℝ) < (N:ℝ)^(1/13:ℝ) := by linarith
  rw [show (-1/13:ℝ) = -(1/13) by norm_num, Real.rpow_neg (Nat.cast_nonneg N), ← div_eq_mul_inv,
    div_le_one hpos]
  linarith

/-- The block rescaling, with the score construction (RS9) as the explicit hypothesis `hRS9`. -/
theorem block_rescaling_of (δ σ T pad Cdata cdata Cstar Cext Cocc : ℝ)
    (hRS9 : ∀ (δ σ T pad Cdata cdata : ℝ), 0 < δ → δ ≤ 1/100 →
      ∃ Cscore : ℝ, 0 < Cscore ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (f : ℝ → Phase → ℝ),
        RepulsiveData T pad Cdata cdata f → ∀ (t₀ t : ℝ),
        t₀ ∈ Icc 0 T → t₀+t ≤ T → 0 ≤ t → t ≤ blockH N → ∀ p : StressParams, p.N = N →
        p.T = t*bumpW δ N/coreRadius δ N →
        ∃ g : ℝ × Phase → ℝ, StressScore p Cscore g ∧ ∀ u ∈ Icc 0 p.T, ∀ z : Phase,
          g (u,z) = -((bumpW δ N)^2)⁻¹ *
            Real.log (f (t₀+coreRadius δ N*u/bumpW δ N) (coreRadius δ N • z.1,bumpW δ N • z.2)))
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hext : 0 ≤ Cext) (hocc : 0 ≤ Cocc) :
    ∃ B Cscore : ℝ, 0 < B ∧ 0 < Cscore ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar →
      RepulsiveData T pad Cdata cdata b.f →
      b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T →
      0 ≤ b.len → b.len ≤ blockH N →
      (∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3) →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        (blockActive b es t).card ≤ blockBudget b →
        blockExterior b es t ≤ Cext*blockBudget b*blockH N →
        RegularOccupation b es t Cocc →
      ∃ p : StressParams, ∃ hN : p.N=N, p.k=blockBudget b ∧
        p.T=t*bumpW δ N/coreRadius δ N ∧ p.lam=localLambda δ N ∧
        fixedStressParams p 5 δ σ B ∧ p.T ≤ (N:ℝ)^(5/12:ℝ) ∧
      ∃ n : ℕ, ∃ a : StressPaths n, StressData p a ∧
      ∃ full : FullStress p a, full.Valid p a ∧ ExteriorOccupation p a full Cocc ∧
        (∀ u ∈ Icc 0 p.T, ∀ i : Fin p.N,
          full.paths.x u i = (coreRadius δ N)⁻¹ • (blockPath b (coreRadius δ N*u/bumpW δ N) (Fin.cast hN i)).1 ∧
          full.paths.v u i = (bumpW δ N)⁻¹ • (blockPath b (coreRadius δ N*u/bumpW δ N) (Fin.cast hN i)).2) ∧
        (∀ i : Fin p.N, i ∈ Set.range full.embed ↔
          (Fin.cast hN i) ∈ finalBlockSet b es t) ∧
      ∃ m : ℝ → Finset (Fin n), GrowingList p m ∧
        (∀ u ∈ Icc 0 p.T, ∀ i, i ∈ m u ↔ Fin.cast hN (full.embed i) ∈ blockActive b es (coreRadius δ N*u/bumpW δ N)) ∧
        growingExterior p a m ≤ Cext*(p.k:ℝ)*(blockH N)/(bumpW δ N) ∧
        (bumpW δ N)^2*growingImpulse p a m=blockImpulse b es t ∧
      ∃ g : ℝ × Phase → ℝ, StressScore p Cscore g ∧
        (∀ u ∈ Icc 0 p.T, ∀ z,
          g (u,z) = -((bumpW δ N)^2)⁻¹*
            Real.log (b.f (b.t₀+coreRadius δ N*u/bumpW δ N)
              (coreRadius δ N • z.1,bumpW δ N • z.2))) ∧
        (bumpW δ N)^2*signedGrowingWork p a m g=blockSigned b es t (fun u => score b.f (b.t₀+u)) := by
  obtain ⟨Cscore, hCscore, N₉, hN₉⟩ := hRS9 δ σ T pad Cdata cdata hδ hδ'
  obtain ⟨N₁, hN₁⟩ := stress_params_valid δ σ Cstar hδ hδ' hσ hσ' hCs
  refine ⟨1, Cscore, one_pos, hCscore, max (max N₉ N₁) (max 2 (max ⌈Cstar+5⌉₊ ⌈(Cext+1)^13⌉₊)), ?_⟩
  intro N hN hN2 b hδb hσb hCb hdata hinit ht0T hT hlen0 hlenH hbound es hes t ht hcard hextb hocc'
  subst hδb hσb hCb
  simp only [max_le_iff] at hN
  obtain ⟨⟨h9, h1⟩, _, hA, hB⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hc := rs_core_pos b.δ N hN2
  have hW := rs_bump_pos b.δ N hN2
  have hbig : b.Cstar + 5 ≤ (N:ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hA)
  have hBig : (Cext+1)^13 ≤ (N:ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hB)
  have hσ1 : b.σ < 1 := by linarith
  have hlen_t : t ≤ blockH N := le_trans ht.2 hlenH
  have hT0 : 0 ≤ t*bumpW b.δ N/coreRadius b.δ N := div_nonneg (mul_nonneg ht.1 hW.le) hc.le
  have hTle : t*bumpW b.δ N/coreRadius b.δ N ≤ localTime b.δ N :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlen_t hW.le) hc.le
  have hstress := hN₁ N h1 (blockBudget b) (t*bumpW b.δ N/coreRadius b.δ N) 1 rfl hT0 hTle zero_le_one
    (rsParams b t 1) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
  have hr : Set.range (rsEmb b es t) = ((finalBlockSet b es t : Finset (Fin N)) : Set (Fin N)) :=
    Finset.range_orderEmbOfFin _ _
  have hkey : (bumpW b.δ N)⁻¹ * blockExterior b es t ≤ (blockBudget b:ℝ) := by
    have hHW := rs_HW_le b.δ hδ hδ' N hN1
    have hcext := rs_cext_bound Cext hext N hBig
    have hratio : Cext * (blockH N / bumpW b.δ N) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hHW hext) hcext
    have h1' : (bumpW b.δ N)⁻¹ * blockExterior b es t
        ≤ (bumpW b.δ N)⁻¹ * (Cext*(blockBudget b:ℝ)*blockH N) :=
      mul_le_mul_of_nonneg_left hextb (inv_nonneg.mpr hW.le)
    have h2' : (bumpW b.δ N)⁻¹ * (Cext*(blockBudget b:ℝ)*blockH N)
        = (blockBudget b:ℝ) * (Cext * (blockH N / bumpW b.δ N)) := by ring
    have hk : (0:ℝ) ≤ blockBudget b := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hratio hk
    linarith
  have hext_sum : ∫ s in Icc 0 (rsParams b t 1).T,
      ∑ i : Fin (finalBlockSet b es t).card, ‖(rsSel b es t 1).f s i‖
      ≤ (1:ℝ) * ((rsParams b t 1).k:ℝ) := by
    rw [one_mul]
    exact le_trans (rs_ext_sum_le b es hN2 hinit hσ hσ1 t 1 ht.1) hkey
  have hSD : StressData (rsParams b t 1) (rsSel b es t 1) :=
    { valid := hstress.1
      count := hcard
      continuous_x := fun i => ((continuous_apply (rsEmb b es t i)).comp
        (rs_full_continuous b hN2 hinit).1).continuousOn
      continuous_v := fun i => ((continuous_apply (rsEmb b es t i)).comp
        (rs_full_continuous b hN2 hinit).2).continuousOn
      distinct := fun _ _ i j hij => rs_full_distinct b hN2 hinit _ (rsEmb b es t i) (rsEmb b es t j)
        (fun h => hij ((rsEmb b es t).injective h))
      pos_ode := fun i s hs => rs_sel_pos_ode b es hN2 hinit hσ hσ1 t 1 ht.1 i s hs
      ext_meas := fun i => (rs_sel_f_cont b es hN2 hinit t 1 i).measurable
      ext_int := fun i => (rs_sel_f_cont b es hN2 hinit t 1 i).integrableOn_Icc
      vel_ode := fun i s hs => rs_sel_vel b es hN2 hinit hσ hσ1 t 1 ht.1 i s hs
      polyBound := fun s hs i j => rs_polyBound b es hN2 hδ hδ' hCs hbig hbound t 1 ht hlenH s hs i j
      ext_sum := hext_sum }
  have hGL := growing_list_of_trace b es hes.1 (rsParams b t 1) rfl (finalBlockSet b es t).card
    (rsEmb b es t)
  have hGE : growingExterior (rsParams b t 1) (rsSel b es t 1)
      (fun u => Finset.univ.filter (fun i : Fin (finalBlockSet b es t).card =>
        rsEmb b es t i ∈ blockActive b es (coreRadius b.δ N*u/bumpW b.δ N)))
      ≤ Cext*((rsParams b t 1).k:ℝ)*(blockH N)/(bumpW b.δ N) := by
    refine le_trans (rs_growing_le b es hes.1 hN2 hinit hσ hσ1 t 1 ht.1) ?_
    have h1' := mul_le_mul_of_nonneg_left hextb (inv_nonneg.mpr hW.le)
    calc (bumpW b.δ N)⁻¹ * blockExterior b es t
        ≤ (bumpW b.δ N)⁻¹ * (Cext*(blockBudget b:ℝ)*blockH N) := h1'
      _ = Cext*(blockBudget b:ℝ)*(blockH N)/(bumpW b.δ N) := by ring
  have hcov : ∀ ℓ : Fin N, ℓ ∈ blockActive b es t ↔
      ∃ i : Fin (finalBlockSet b es t).card, Fin.cast rfl (rsEmb b es t i) = ℓ := by
    intro ℓ
    constructor
    · intro h
      have hmem : ℓ ∈ Set.range (rsEmb b es t) := by rw [hr]; exact h
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      have hmem : rsEmb b es t i ∈ Set.range (rsEmb b es t) := Set.mem_range_self i
      rw [hr] at hmem
      exact hmem
  have himp := impulse_change_of_variables b es t hN2 (rsParams b t 1) rfl rfl ht.1 rfl rfl hσ hσ1
    hinit (finalBlockSet b es t).card (rsSel b es t 1) (rsEmb b es t) (fun _ _ _ => ⟨rfl, rfl⟩) hcov
  have hRS9g := hN₉ N h9 b.f hdata b.t₀ t ht0T (by linarith [ht.2]) ht.1 hlen_t
    (rsParams b t 1) rfl rfl
  obtain ⟨g, hgS, hgv⟩ := hRS9g
  have hsgn := signed_change_of_variables b es t hN2 (rsParams b t 1) rfl rfl ht.1 rfl rfl hσ hσ1
    (finalBlockSet b es t).card (rsSel b es t 1) (rsEmb b es t) g (fun _ _ _ => ⟨rfl, rfl⟩) hgv hcov
  refine ⟨rsParams b t 1, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hstress.2,
    (finalBlockSet b es t).card, rsSel b es t 1, hSD, ⟨rsFull b, rsEmb b es t⟩,
    rs_full_valid b es hN2 hinit hσ hσ1 t 1 ht.1, rs_exterior b es hN2 t 1 Cocc hocc',
    fun _ _ _ => ⟨rfl, rfl⟩, fun i => ?_, ?_⟩
  · show i ∈ Set.range (rsEmb b es t) ↔ _
    rw [hr]
    exact Iff.rfl
  · exact ⟨_, hGL, fun u _ i => ⟨fun h => (Finset.mem_filter.1 h).2,
      fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩, hGE, himp, g, hgS,
      fun u hu z => hgv u hu z, hsgn⟩

theorem block_absolute_and_score_of (δ σ T pad Cdata cdata Cstar Cext Cocc : ℝ)
    (hRS9 : ∀ (δ σ T pad Cdata cdata : ℝ), 0 < δ → δ ≤ 1/100 →
      ∃ Cscore : ℝ, 0 < Cscore ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (f : ℝ → Phase → ℝ),
        RepulsiveData T pad Cdata cdata f → ∀ (t₀ t : ℝ),
        t₀ ∈ Icc 0 T → t₀+t ≤ T → 0 ≤ t → t ≤ blockH N → ∀ p : StressParams, p.N = N →
        p.T = t*bumpW δ N/coreRadius δ N →
        ∃ g : ℝ × Phase → ℝ, StressScore p Cscore g ∧ ∀ u ∈ Icc 0 p.T, ∀ z : Phase,
          g (u,z) = -((bumpW δ N)^2)⁻¹ *
            Real.log (f (t₀+coreRadius δ N*u/bumpW δ N) (coreRadius δ N • z.1,bumpW δ N • z.2)))
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hext : 0 ≤ Cext) (hocc : 0 ≤ Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar →
      RepulsiveData T pad Cdata cdata b.f →
      b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T →
      0 ≤ b.len → b.len ≤ blockH N →
      (∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3) →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        (blockActive b es t).card ≤ blockBudget b →
        blockExterior b es t ≤ Cext*blockBudget b*blockH N →
        RegularOccupation b es t Cocc →
      let k := (blockBudget b:ℝ)
      let W := bumpW δ N
      let s := scatterS δ N
      blockImpulse b es t ≤ C*k^2*W*s ∧
      |blockSigned b es t (fun u => score b.f (b.t₀+u))| ≤
        C*(N:ℝ)^(δ/4)*(k^(3/2:ℝ)*W*s+k^2*s^2)
  := by
  obtain ⟨B, Cscore, hB, hCscore, N₀, hN₀⟩ :=
    block_rescaling_of δ σ T pad Cdata cdata Cstar Cext Cocc hRS9 hδ hδ' hσ hσ' hCs hext hocc
  obtain ⟨C, hC, N₁, hN₁⟩ :=
    block_work_rescaled δ σ B Cocc Cscore 0 Cext hδ hδ' hσ hσ' hB.le hocc hCscore.le le_rfl hext
  refine ⟨C, hC, max N₀ N₁, ?_⟩
  intro N hN hN2 b hδb hσb hCb hdata hinit ht0T hT hlen0 hlenH hbound es hes t ht hcard hextb hocc'
  obtain ⟨h0, h1⟩ := max_le_iff.1 hN
  obtain ⟨p, hpN, hpk, hpT, hplam, hfix, hpTle, n, a, hSD, full, hfull, hocc2, _, _, m, hGL,
    _, _, himp, g, hgS, _, hsgn⟩ :=
    hN₀ N h0 hN2 b hδb hσb hCb hdata hinit ht0T hT hlen0 hlenH hbound es hes t ht hcard hextb hocc'
  have hNp : N₁ ≤ p.N := by rw [hpN]; exact h1
  have hTp : p.T ≤ (p.N:ℝ)^(5/12:ℝ) := by rw [hpN]; exact hpTle
  have hlamp : p.lam = localLambda δ p.N := by rw [hpN]; exact hplam
  have hW := hN₁ p a hfix hNp hSD hTp hlamp full hfull hocc2 m hGL
  have hWI := hW.1
  have hWS := hW.2.1
  dsimp only at hWI hWS ⊢
  rw [hpN] at hWI hWS
  have hpk' : (p.k:ℝ) = (blockBudget b:ℝ) := by rw [hpk]
  have hIm : blockImpulse b es t ≤ C*((blockBudget b:ℝ))^2*bumpW δ N*scatterS δ N := by
    rw [← himp, ← hpk']
    exact hWI
  have hSg : |blockSigned b es t (fun u => score b.f (b.t₀+u))| ≤
      C*(N:ℝ)^(δ/4)*((blockBudget b:ℝ)^(3/2:ℝ)*bumpW δ N*scatterS δ N+(blockBudget b:ℝ)^2*scatterS δ N^2) := by
    rw [← hsgn, abs_mul, abs_of_nonneg (sq_nonneg _), ← hpk']
    exact hWS g hgS
  exact ⟨hIm, hSg⟩

end RepulsiveChaos
