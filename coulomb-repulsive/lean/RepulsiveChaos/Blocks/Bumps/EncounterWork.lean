module
public import RepulsiveChaos.Blocks.Bumps.BumpVelocity
public import RepulsiveChaos.Blocks.Bumps.SignedGen
public import RepulsiveChaos.Blocks.Bumps.Family
public import RepulsiveChaos.Blocks.Rescale
public import RepulsiveChaos.Long.Endgame
public import RepulsiveChaos.Infra.ProfileMin

/-! # Part EB2: `encounter_bump_work_bound` (signed work of the encounter bumps at the end of a block). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open scoped RepulsiveChaos.MinProfile
open MeasureTheory Set Classical

/-- `logScale N ≤ K N^{δ/4}` for `N ≥ 1`. -/
theorem logScale_rpow_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → logScale N ≤ K * (N:ℝ)^(δ/4) := by
  refine ⟨2^(δ/4)/(δ/4), div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith), fun N hN => ?_⟩
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have h1 := Real.log_le_rpow_div (x := 2*(N:ℝ)) (by positivity) (by linarith : (0:ℝ) < δ/4)
  have h2 : (2*(N:ℝ))^(δ/4) = 2^(δ/4) * (N:ℝ)^(δ/4) := Real.mul_rpow (by norm_num) hN0.le
  unfold logScale
  rw [h2] at h1
  calc Real.log (2*(N:ℝ)) ≤ 2^(δ/4) * (N:ℝ)^(δ/4) / (δ/4) := h1
    _ = 2^(δ/4)/(δ/4) * (N:ℝ)^(δ/4) := by ring

/-- Algebra of `workScale` at a localLambda: `W² · workScale = (L+E)(W s k^{3/2} + s² k²)`. -/
theorem workScale_algebra (W s k L E : ℝ) (hW : 0 < W) (hs : 0 ≤ s) :
    W^2 * ((L + E) * (Real.sqrt (s^2/W^2) * k^(3/2:ℝ) + (s^2/W^2) * k^2)) =
      (L + E) * (W*s*k^(3/2:ℝ) + s^2*k^2) := by
  have hsq : Real.sqrt (s^2/W^2) = s/W := by
    rw [← div_pow]
    exact Real.sqrt_sq (div_nonneg hs hW.le)
  rw [hsq]
  field_simp

/-- (EB2) Signed work of the encounter bumps (assembly), at the end `t = b.len` of a block. -/
theorem encounter_bump_work_bound (δ σ T pad Cdata cdata Cstar Cext Cocc : ℝ) (ψ : Pos → ℝ) (hψ : EntryBump ψ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCs : 0 < Cstar) (hext : 0 ≤ Cext) (hocc : 0 ≤ Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar →
      RepulsiveData T pad Cdata cdata b.f → b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T → 0 ≤ b.len → b.len ≤ blockH N →
      (∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3) →
      ∀ es, EntryTraceValid b es → (∀ e ∈ es, e.time ≤ b.len) → (blockActive b es b.len).card ≤ blockBudget b →
        blockExterior b es b.len ≤ Cext*blockBudget b*blockH N → RegularOccupation b es b.len Cocc →
        |blockSigned b es b.len (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| ≤
          C*(N:ℝ)^(δ/4)*(((blockBudget b:ℝ))^(3/2:ℝ)*bumpW δ N*scatterS δ N+((blockBudget b:ℝ))^2*(scatterS δ N)^2) := by
  obtain ⟨Cbump, hCbump, hEB1⟩ := encounter_bump_family ψ hψ
  have hσ1 : σ < 1 := by linarith
  obtain ⟨Cinput, hCinput, Npre, hpre⟩ :=
    prefix_input_from_occupation 5 δ σ 1 Cocc (by norm_num) hδ hδ' hσ hσ' zero_le_one hocc
  obtain ⟨Cnom, hCnom, Nnom, hnom⟩ := nominal_removable_bound 5 δ σ 1 (δ/4) Cinput Cbump Cext hδ
    (by norm_num) hσ hσ1 zero_le_one (by linarith) (by linarith) hCinput hCbump hext
  obtain ⟨N₁, hN₁⟩ := stress_params_valid δ σ Cstar hδ hδ' hσ hσ' hCs
  obtain ⟨Ngap, hgap⟩ := block_scale_gaps δ σ Cstar hδ hδ' hσ hσ' hCs
  obtain ⟨K, hK0, hK⟩ := logScale_rpow_bound δ hδ
  refine ⟨Cnom * (K+1), mul_pos hCnom (by linarith), max (max Npre Nnom) (max (max N₁ Ngap)
    (max 2 (max ⌈Cstar+5⌉₊ ⌈(Cext+1)^13⌉₊))), ?_⟩
  intro N hN hN2 b hδb hσb hCb _hdata hinit _ht0T _hT hlen0 hlenH hbound es hes hall hcard hextb hocc'
  subst hδb hσb hCb
  simp only [max_le_iff] at hN
  obtain ⟨⟨hpreN, hnomN⟩, ⟨hN1N, hgapN⟩, -, hA', hB'⟩ := hN
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN2
  have hbig : b.Cstar + 5 ≤ (N:ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hA')
  have hBig : (Cext+1)^13 ≤ (N:ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hB')
  have hc := rs_core_pos b.δ N hN2
  have hW := rs_bump_pos b.δ N hN2
  have hT0 : 0 ≤ b.len*bumpW b.δ N/coreRadius b.δ N := div_nonneg (mul_nonneg hlen0 hW.le) hc.le
  have hTle : b.len*bumpW b.δ N/coreRadius b.δ N ≤ localTime b.δ N :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlenH hW.le) hc.le
  have hstress := hN₁ N hN1N (blockBudget b) (b.len*bumpW b.δ N/coreRadius b.δ N) 1 rfl hT0 hTle zero_le_one
    (rsParams b b.len 1) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
  have hfixed : fixedStressParams (rsParams b b.len 1) 5 b.δ b.σ 1 := ⟨rfl, rfl, rfl, rfl⟩
  have ht : b.len ∈ Icc 0 b.len := ⟨hlen0, le_rfl⟩
  have hr : Set.range (rsEmb b es b.len) = ((finalBlockSet b es b.len : Finset (Fin N)) : Set (Fin N)) :=
    Finset.range_orderEmbOfFin _ _
  have hkey : (bumpW b.δ N)⁻¹ * blockExterior b es b.len ≤ (blockBudget b:ℝ) := by
    have hHW := rs_HW_le b.δ hδ hδ' N hN1
    have hcext := rs_cext_bound Cext hext N hBig
    have hratio : Cext * (blockH N / bumpW b.δ N) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hHW hext) hcext
    have h1' : (bumpW b.δ N)⁻¹ * blockExterior b es b.len
        ≤ (bumpW b.δ N)⁻¹ * (Cext*(blockBudget b:ℝ)*blockH N) :=
      mul_le_mul_of_nonneg_left hextb (inv_nonneg.mpr hW.le)
    have h2' : (bumpW b.δ N)⁻¹ * (Cext*(blockBudget b:ℝ)*blockH N)
        = (blockBudget b:ℝ) * (Cext * (blockH N / bumpW b.δ N)) := by ring
    have hk : (0:ℝ) ≤ blockBudget b := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hratio hk
    linarith
  have hext_sum : ∫ s in Icc 0 (rsParams b b.len 1).T,
      ∑ i : Fin (finalBlockSet b es b.len).card, ‖(rsSel b es b.len 1).f s i‖
      ≤ (1:ℝ) * ((rsParams b b.len 1).k:ℝ) := by
    rw [one_mul]
    exact le_trans (rs_ext_sum_le b es hN2 hinit hσ hσ1 b.len 1 ht.1) hkey
  have hSD : StressData (rsParams b b.len 1) (rsSel b es b.len 1) :=
    { valid := hstress.1
      count := hcard
      continuous_x := fun i => ((continuous_apply (rsEmb b es b.len i)).comp
        (rs_full_continuous b hN2 hinit).1).continuousOn
      continuous_v := fun i => ((continuous_apply (rsEmb b es b.len i)).comp
        (rs_full_continuous b hN2 hinit).2).continuousOn
      distinct := fun _ _ i j hij => rs_full_distinct b hN2 hinit _ (rsEmb b es b.len i) (rsEmb b es b.len j)
        (fun h => hij ((rsEmb b es b.len).injective h))
      pos_ode := fun i s hs => rs_sel_pos_ode b es hN2 hinit hσ hσ1 b.len 1 ht.1 i s hs
      ext_meas := fun i => (rs_sel_f_cont b es hN2 hinit b.len 1 i).measurable
      ext_int := fun i => (rs_sel_f_cont b es hN2 hinit b.len 1 i).integrableOn_Icc
      vel_ode := fun i s hs => rs_sel_vel b es hN2 hinit hσ hσ1 b.len 1 ht.1 i s hs
      polyBound := fun s hs i j => rs_polyBound b es hN2 hδ hδ' hCs hbig hbound b.len 1 ht hlenH s hs i j
      ext_sum := hext_sum }
  have hGL := growing_list_of_trace b es hes.1 (rsParams b b.len 1) rfl (finalBlockSet b es b.len).card
    (rsEmb b es b.len)
  have hGE : growingExterior (rsParams b b.len 1) (rsSel b es b.len 1)
      (fun u => Finset.univ.filter (fun i : Fin (finalBlockSet b es b.len).card =>
        rsEmb b es b.len i ∈ blockActive b es (coreRadius b.δ N*u/bumpW b.δ N)))
      ≤ Cext*((rsParams b b.len 1).k:ℝ)*(blockH N)/(bumpW b.δ N) := by
    refine le_trans (rs_growing_le b es hes.1 hN2 hinit hσ hσ1 b.len 1 ht.1) ?_
    have h1' := mul_le_mul_of_nonneg_left hextb (inv_nonneg.mpr hW.le)
    calc (bumpW b.δ N)⁻¹ * blockExterior b es b.len
        ≤ (bumpW b.δ N)⁻¹ * (Cext*(blockBudget b:ℝ)*blockH N) := h1'
      _ = Cext*(blockBudget b:ℝ)*(blockH N)/(bumpW b.δ N) := by ring
  have hGE2 : growingExterior (rsParams b b.len 1) (rsSel b es b.len 1)
      (fun u => Finset.univ.filter (fun i : Fin (finalBlockSet b es b.len).card =>
        rsEmb b es b.len i ∈ blockActive b es (coreRadius b.δ N*u/bumpW b.δ N)))
      ≤ Cext * ((rsParams b b.len 1).k:ℝ) := by
    refine le_trans hGE ?_
    have hr1 : blockH N / bumpW b.δ N ≤ 1 :=
      le_trans (rs_HW_le b.δ hδ hδ' N hN1)
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by norm_num))
    have hk : (0:ℝ) ≤ ((rsParams b b.len 1).k:ℝ) := Nat.cast_nonneg _
    calc Cext*((rsParams b b.len 1).k:ℝ)*(blockH N)/(bumpW b.δ N)
        = Cext*((rsParams b b.len 1).k:ℝ)*(blockH N/bumpW b.δ N) := by ring
      _ ≤ Cext*((rsParams b b.len 1).k:ℝ)*1 := mul_le_mul_of_nonneg_left hr1 (mul_nonneg hext hk)
      _ = Cext*((rsParams b b.len 1).k:ℝ) := by ring
  have hcov : ∀ ℓ : Fin N, ℓ ∈ blockActive b es b.len ↔
      ∃ i : Fin (finalBlockSet b es b.len).card, Fin.cast rfl (rsEmb b es b.len i) = ℓ := by
    intro ℓ
    constructor
    · intro h
      have hmem : ℓ ∈ Set.range (rsEmb b es b.len) := by rw [hr]; exact h
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      have hmem : rsEmb b es b.len i ∈ Set.range (rsEmb b es b.len) := Set.mem_range_self i
      rw [hr] at hmem
      exact hmem
  have hpfx := hpre (rsParams b b.len 1) (rsSel b es b.len 1) hfixed hpreN hSD hstress.2
    ⟨rsFull b, rsEmb b es b.len⟩ (rs_full_valid b es hN2 hinit hσ hσ1 b.len 1 hlen0)
    (rs_exterior b es hN2 b.len 1 Cocc hocc')
  have hkT : ((rsParams b b.len 1).k:ℝ) ≤ localTime b.δ N := (hgap N hgapN).2.2.1
  obtain ⟨bu, hbuV, hbuEq⟩ := hEB1 b es hes hall (rsParams b b.len 1) rfl rfl rfl hcard
  have hbd := hnom (rsParams b b.len 1) (rsSel b es b.len 1) hfixed hnomN hSD hpfx (localTime b.δ N)
    hTle hkT _ hGL hGE2 bu hbuV
  have hvgQ : ∀ s ∈ Icc 0 (rsParams b b.len 1).T, ∀ k : Fin (finalBlockSet b es b.len).card,
      velGrad (fun q => nominalRemovableTest (localTime b.δ N) bu q) s
        ((rsSel b es b.len 1).x s k, (rsSel b es b.len 1).v s k) =
      (bumpW b.δ N)⁻¹ • (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)
        (coreRadius b.δ N*s/bumpW b.δ N)
        (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast rfl (rsEmb b es b.len k))) := by
    intro s hs k
    rw [bump_velGrad ψ hψ b es bu s (fun z => hbuEq s hs z) hW _ _]
    have hx : coreRadius b.δ N • (rsSel b es b.len 1).x s k =
        (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast rfl (rsEmb b es b.len k))).1 := by
      show coreRadius b.δ N • ((coreRadius b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)
        (rsEmb b es b.len k)).1) = _
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
      rfl
    have hv : bumpW b.δ N • (rsSel b es b.len 1).v s k =
        (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast rfl (rsEmb b es b.len k))).2 := by
      show bumpW b.δ N • ((bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)
        (rsEmb b es b.len k)).2) = _
      rw [smul_smul, mul_inv_cancel₀ hW.ne', one_smul]
      rfl
    rw [hx, hv]
  have hsgn := signed_change_gen b es b.len hN2 (rsParams b b.len 1) rfl rfl hlen0 rfl rfl hσ hσ1
    (finalBlockSet b es b.len).card (rsSel b es b.len 1) (rsEmb b es b.len)
    (fun q => nominalRemovableTest (localTime b.δ N) bu q) (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2) hvgQ hcov
  have hsabs : |blockSigned b es b.len (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| =
      (bumpW b.δ N)^2 * |signedGrowingWork (rsParams b b.len 1) (rsSel b es b.len 1)
        (fun u => Finset.univ.filter (fun i : Fin (finalBlockSet b es b.len).card =>
          rsEmb b es b.len i ∈ blockActive b es (coreRadius b.δ N*u/bumpW b.δ N)))
        (fun q => nominalRemovableTest (localTime b.δ N) bu q)| := by
    rw [← hsgn, abs_mul, abs_of_pos (pow_pos hW 2)]
    rfl
  have hs0 : 0 ≤ scatterS b.δ N := by unfold scatterS; exact Real.sqrt_nonneg _
  have hk0 : (0:ℝ) ≤ (blockBudget b:ℝ) := Nat.cast_nonneg _
  have hwork := workScale_algebra (bumpW b.δ N) (scatterS b.δ N) ((blockBudget b:ℝ))
    (logScale N) ((N:ℝ)^(b.δ/4)) hW hs0
  have hwS : (bumpW b.δ N)^2 * workScale (rsParams b b.len 1) (b.δ/4) =
      (logScale N + (N:ℝ)^(b.δ/4)) * (bumpW b.δ N * scatterS b.δ N * ((blockBudget b:ℝ))^(3/2:ℝ)
        + (scatterS b.δ N)^2 * ((blockBudget b:ℝ))^2) := by
    show (bumpW b.δ N)^2 * ((logScale N + (N:ℝ)^(b.δ/4)) * (Real.sqrt (localLambda b.δ N) *
      ((blockBudget b:ℕ):ℝ)^(3/2:ℝ) + localLambda b.δ N * ((blockBudget b:ℕ):ℝ)^2)) = _
    unfold localLambda
    exact hwork
  have hLE : logScale N + (N:ℝ)^(b.δ/4) ≤ (K+1)*(N:ℝ)^(b.δ/4) := by
    rw [add_mul, one_mul]; linarith [hK N hN1]
  have hX0 : 0 ≤ bumpW b.δ N * scatterS b.δ N * ((blockBudget b:ℝ))^(3/2:ℝ)
      + (scatterS b.δ N)^2 * ((blockBudget b:ℝ))^2 :=
    add_nonneg (mul_nonneg (mul_nonneg hW.le hs0) (Real.rpow_nonneg hk0 _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hbd' : |blockSigned b es b.len (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| ≤
      (bumpW b.δ N)^2 * (Cnom * workScale (rsParams b b.len 1) (b.δ/4)) := by
    rw [hsabs]
    exact mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
  calc |blockSigned b es b.len (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)|
      ≤ (bumpW b.δ N)^2 * (Cnom * workScale (rsParams b b.len 1) (b.δ/4)) := hbd'
    _ = Cnom * ((bumpW b.δ N)^2 * workScale (rsParams b b.len 1) (b.δ/4)) := by ring
    _ = Cnom * ((logScale N + (N:ℝ)^(b.δ/4)) * (bumpW b.δ N * scatterS b.δ N * ((blockBudget b:ℝ))^(3/2:ℝ)
        + (scatterS b.δ N)^2 * ((blockBudget b:ℝ))^2)) := by rw [hwS]
    _ ≤ Cnom * (((K+1)*(N:ℝ)^(b.δ/4)) * (bumpW b.δ N * scatterS b.δ N * ((blockBudget b:ℝ))^(3/2:ℝ)
        + (scatterS b.δ N)^2 * ((blockBudget b:ℝ))^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLE hX0) hCnom.le
    _ = (Cnom*(K+1))*(N:ℝ)^(b.δ/4)*(((blockBudget b:ℝ))^(3/2:ℝ)*bumpW b.δ N*scatterS b.δ N
        + ((blockBudget b:ℝ))^2*(scatterS b.δ N)^2) := by ring

end RepulsiveChaos.BlockTestSplit
