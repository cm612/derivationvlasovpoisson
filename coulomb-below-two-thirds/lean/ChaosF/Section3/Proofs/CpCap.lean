module

public import ChaosF.Section3.Proofs.RfQA
public import ChaosF.Section3.Proofs.CpCapA
public import ChaosF.Section3.Proofs.CpCapB
public import ChaosF.Section3.Proofs.CpCapC
public import ChaosF.Section3.Proofs.MkDataB
public import ChaosF.Section3.MixedDefs

/-! # Part F, Section 3: `capacity_of` (FILE CpCap, prefix `cp_cap_`)

The body of `capacity` (Mixed.lean) as a theorem with the signed estimate `hS` as an explicit
hypothesis. Assembly: the data of `mk_data`, `rf_q_pre` (RfQA: `cp_pre` with the gain term, the
exterior term and the tail bounded) on the single slab `[u₀, t₂)`, the sources of `cp_cap_src`, the
pointwise bound `cp_cap_point`, and the absorption `cp_cap_absorb` of the quadratic term. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

/-- **The capacity estimate with the signed estimate as a hypothesis** (body of `capacity`). -/
theorem capacity_of (hS : Work.SignedUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ)
    (m₀ m₁ ma : ℕ) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ (r : Bool) (g U : ℝ), IsLevel N g → cStar ≤ g → Uc N r g / 2 ≤ U → U ≤ (N : ℝ) ^ 5 →
        ∀ u₀ a t₂ : ℝ, 0 ≤ u₀ → (N : ℝ) ^ (-(ma : ℝ)) ≤ a → a ≤ 2 * sc eH N → t₂ ∈ Icc u₀ (min t (u₀ + a)) →
          ∀ (𝒞 : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ))) (j : (Fin 3 → ℤ) × (Fin 3 → ℤ) → Fin N), (∀ e ∈ 𝒞, D.kind (j e) = .primary) →
            ∑ e ∈ 𝒞, U / (charge N / D.ε) * (∫ u in u₀..(min t₂ (max u₀ (H.entry D (j e)))), ∑ i ∈ (H.cur D u).filter (fun i => D.r u i (j e) ≤ D.bj (j e) ∧
                U / 2 ≤ ‖(D.γ u i).2 - (D.bar u (j e)).2‖ ∧ ‖(D.γ u i).2 - (D.bar u (j e)).2‖ ≤ 2 * U ∧
                ∀ c : Fin 3, ⌊((D.γ u i).1 c - (u - u₀) * (D.γ u i).2 c) / (a * sc eW N)⌋ = e.1 c ∧ ⌊(D.γ u i).2 c / sc eW N⌋ = e.2 c), D.F u i (j e)) ≤
              C * logScale N ^ m * D.k := by
  obtain ⟨Cz, -, hCzB⟩ := Cutoff.exists_bound hζ
  obtain ⟨C₁, hC₁, hcore⟩ := cp_cap_core ζ hζ
  refine ⟨2, fun K CR hK hCR => ?_⟩
  obtain ⟨C₀, hC₀, N₁, hDat⟩ := mk_data ζ hζ T pad Cf cf m₀ m₁ K CR hK hCR
  obtain ⟨C, hC, N₂, hpre⟩ := rf_q_pre hS Cz C₀ hC₀
  obtain ⟨Cv, hCv, N₃, hsrc⟩ := cp_cap_src ζ hζ T pad Cf cf m₀ m₁ K CR 100 hK hCR
  obtain ⟨N₄, hnum⟩ := mk_numeric CR hCR
  obtain ⟨N₅, hUW⟩ := rf_Uc_W
  obtain ⟨N₆, habs⟩ := rf_polylog (2 * C) (1 / 100000) 2 (by norm_num)
  refine ⟨10 * C * C₁ * Real.exp 2 + 1, by positivity, max (max (max N₁ N₂) (max N₃ N₄)) (max (max N₅ N₆) 3), ?_⟩
  intro f N hN hN2 D hζD hR H hH n t hP r g U hg hcg hUc hU5 u₀ a t₂ hu₀ haa haH ht₂ 𝒞 j hkind
  have hx : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL1 := rf_one_le_log hN2
  have hD := hDat f N (by omega) hN2 D hζD hR H hH n t hP
  have hgE : g ≤ EStar := hg.1.2
  obtain ⟨hU, h8U, hLW⟩ := hUW N (by omega) hN2 r g U hcg hgE hUc
  have ha : 0 < a := lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) haa
  have hu₀t₂ : u₀ ≤ t₂ := ht₂.1
  have ht₂' : t₂ ≤ min t (u₀ + a) := ht₂.2
  have ht₂t : t₂ ≤ t := ht₂'.trans (min_le_left _ _)
  have ht0 : 0 ≤ t := hD.horizon.1
  have hε : 0 < D.ε := hD.pos.2.1
  have hW : 0 < sc eW N := hD.pos.1
  have hk1 : 1 ≤ D.k := hD.pos.2.2.1
  obtain ⟨hβ1, hβ2⟩ := hR.physical.beta
  obtain ⟨-, -, -, -, hH1, hHW⟩ := hnum N (by omega) (by omega) D.β hβ1 hβ2
  have ht1 : t ≤ 1 := hP.1.2.2.1.trans (hR.physical.range.2.trans hH1)
  have hεlo : (N : ℝ) ^ (-(3 : ℝ)) ≤ D.ε := by
    have e : D.ε = coreRadius D.β N := rfl
    rw [e, coreRadius]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  -- the positive boxes
  obtain ⟨𝒞', h𝒞'⟩ : ∃ 𝒞' : Finset cp_Lat, 𝒞' = 𝒞.filter (fun e => ∃ u ∈ Icc u₀ t₂, u < H.entry D (j e) ∧
      ∃ i ∈ H.cur D u, D.r u i (j e) ≤ D.bj (j e) ∧ U / 2 ≤ ‖(D.γ u i).2 - (D.bar u (j e)).2‖ ∧
      ‖(D.γ u i).2 - (D.bar u (j e)).2‖ ≤ 2 * U ∧
      ∀ c : Fin 3, ⌊((D.γ u i).1 c - (u - u₀) * (D.γ u i).2 c) / (a * sc eW N)⌋ = e.1 c ∧
        ⌊(D.γ u i).2 c / sc eW N⌋ = e.2 c) := ⟨_, rfl⟩
  have hmem' : ∀ e ∈ 𝒞', e ∈ 𝒞 := fun e he => by
    rw [h𝒞'] at he; exact (Finset.mem_filter.1 he).1
  have hLpos : 0 ≤ logScale N := le_trans zero_le_one hL1
  obtain ⟨h8Cv, X, V, Xd, Vd, J, hJu, hJt, hJI, hc1, hcont, hder, hpos, hupper, hsrcX⟩ :=
    hsrc f N (by omega) hN2 D hζD hR H hH n t hP (sc eW N) U (100 * logScale N) u₀ a t₂ hW le_rfl h8U
      (by linarith) le_rfl hu₀ hu₀t₂ ht₂' 𝒞' j (fun e he => hkind e (hmem' e he))
      (fun e he => by rw [h𝒞'] at he; exact (Finset.mem_filter.1 he).2)
  set P : Work.Pars := ⟨sc eW N, D.ε, D.k, 2 * sc eH N * sc eW N / D.ε, 0⟩ with hPdef
  set A := H.before D n with hAdef
  set s := Work.s P N with hsdef
  have hcharge : 0 < charge N := by
    change 0 < (N : ℝ)⁻¹
    exact inv_pos.2 hx
  have hs2 : s ^ 2 = charge N / D.ε := Real.sq_sqrt (div_pos hcharge hε).le
  have hspos : 0 < s ^ 2 := by rw [hs2]; exact div_pos hcharge hε
  have hWU : sc eW N ≤ U := by linarith
  have hSl : cp_Slabs D.ε U (sc eW N) {0} (fun _ => u₀) (fun _ => t₂) (fun _ => a) :=
    { pos := ⟨hε, hW, hWU, hU⟩
      slab := fun _ _ => ⟨hu₀t₂, ht₂'.trans (min_le_right _ _), ha⟩
      disj := fun m hm m' hm' hne => by
        rw [Finset.mem_singleton] at hm hm'
        exact absurd (hm.trans hm'.symm) hne }
  have key := hpre ζ hζ hCzB N (by omega) hN2 P A (H.entry D) D.γ t hD ht1 hεlo U (sc eW N) Cv {0}
    (fun _ => u₀) (fun _ => t₂) (fun _ => a) (fun _ => 𝒞') (fun _ => X) (fun _ => V) (fun _ => Xd)
    (fun _ => Vd) J le_rfl hSl (fun _ _ => ⟨hu₀, ht₂t⟩) hJI (fun _ _ => ⟨hJu, hJt⟩)
    (fun _ _ e he => hc1 e he) (fun _ _ e he => hcont e he)
    (fun u hu huJ _ _ e he => hder u hu huJ e he) (fun u hu _ _ e he => hpos u hu e he)
    (fun u hu _ _ e he => hupper u hu e he) hCv.le h8Cv hLW hU5
  have hPU : P.U = sc eW N := rfl
  have hPε : P.ε = D.ε := rfl
  have hPk : P.k = D.k := rfl
  rw [← hsdef, hPU, hPε, hPk, div_self hW.ne', Finset.card_singleton] at key
  set Q : ℝ → Fin N → ℝ := fun u i => cp_Qp D.ε s (sc eW N) {0} (fun _ => u₀) (fun _ => t₂) (fun _ => a)
    (fun _ => 𝒞') (fun _ => X) u (D.γ u i).1 (D.γ u i).2 with hQdef
  set I : ℝ := ∫ u in (0 : ℝ)..t, ∑ i ∈ A, Q u i with hIdef
  have hQ0 : ∀ u i, 0 ≤ Q u i := fun u i => cp_Qp_nonneg hε _ _ _
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht0 fun u _ => Finset.sum_nonneg fun i _ => hQ0 u i
  have hγc : ∀ i, ContinuousOn (fun u => (D.γ u i).1) (Icc 0 t) ∧
      ContinuousOn (fun u => (D.γ u i).2) (Icc 0 t) := fun i => cp_IS_cont hD.system i
  have hQI : ∀ i, IntervalIntegrable (fun u => Q u i) volume 0 t := fun i =>
    (cp_PC_Qp hε _ _ _ _ _ (fun _ => X) (fun _ _ e he => (hcont e he).1) _ _ (hγc i).1 (hγc i).2
      ).intervalIntegrable_of le_rfl ht0 le_rfl
  have hQS : IntervalIntegrable (fun u => ∑ i ∈ A, Q u i) volume 0 t := by
    have := IntervalIntegrable.sum A (f := fun i u => Q u i) (μ := volume) (a := 0) (b := t) fun i _ => hQI i
    simpa only [Finset.sum_fn] using this
  set Z : ℝ := D.k * s ^ 2 / U with hZdef
  have hZ0 : 0 ≤ Z := div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hU.le
  set lam : ℝ := s ^ 2 / sc eW N ^ 2 with hlamdef
  have hlam0 : 0 ≤ lam := div_nonneg (sq_nonneg _) (sq_nonneg _)
  set y : ℝ := (N : ℝ) ^ (-(1 / 100000 : ℝ)) with hydef
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx.le _
  have hy1 : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  set κ : ℝ := lam * D.k with hκdef
  have hκ0 : 0 ≤ κ := mul_nonneg hlam0 (by linarith)
  have hκy : κ ≤ y := by
    rw [hκdef, mul_comm, hlamdef, hs2]; exact hD.small
  have hAk : (A.card : ℝ) ≤ D.k := hD.card
  -- the rows
  have hR : rf_R P A D.γ t (sc eW N) U {0} (fun _ => u₀) (fun _ => t₂) (fun _ => a) (fun _ => 𝒞') (fun _ => X) ≤
      κ * (U / s ^ 2 * I) + 3 * D.k * κ := by
    set dens : Fin N → ℝ → ℝ := fun i u => rf_dens D.ε s (sc eW N) U {0} (fun _ => u₀) (fun _ => t₂)
      (fun _ => a) (fun _ => 𝒞') (fun _ => X) D.γ i u with hdens
    have hrow : ∀ i u, lam * rf_L D.ε A D.γ i u ≤ κ := fun i u =>
      mul_le_mul_of_nonneg_left ((rf_L_le_card hε A D.γ i u).trans hAk) hlam0
    have hdI : ∀ i, IntervalIntegrable (dens i) volume 0 t := fun i =>
      (rf_dens_PC hε (fun _ _ e he => (hcont e he).1) hγc i).intervalIntegrable_of le_rfl ht0 le_rfl
    have hd0 : ∀ i u, 0 ≤ dens i u := fun i u =>
      rf_dens_nonneg hε hU.le (fun _ _ => ha) i u
    have hLdI : ∀ i, IntervalIntegrable (fun u => lam * rf_L D.ε A D.γ i u * dens i u) volume 0 t := fun i =>
      (cp_PC_mul (cp_PC_mul (cp_PC_const _) (cp_PC_of_continuousOn
          (rf_L_contOn hε A D.γ (fun j => (hγc j).1) i)))
        (rf_dens_PC hε (fun _ _ e he => (hcont e he).1) hγc i)).intervalIntegrable_of le_rfl ht0 le_rfl
    have hind : ∫ u in (0 : ℝ)..t, (if u ∈ Ico u₀ t₂ then a⁻¹ else 0) ≤ 1 := by
      have e : (fun u => if u ∈ Ico u₀ t₂ then a⁻¹ else (0 : ℝ)) = (Ico u₀ t₂).indicator (fun _ => a⁻¹) := by
        funext u; simp [Set.indicator_apply]
      rw [e, intervalIntegral.integral_of_le ht0, setIntegral_indicator measurableSet_Ico, setIntegral_const,
        smul_eq_mul]
      have h1 : volume.real (Ioc 0 t ∩ Ico u₀ t₂) ≤ a := by
        have h2 : volume.real (Ioc 0 t ∩ Ico u₀ t₂) ≤ volume.real (Ico u₀ t₂) :=
          measureReal_mono inter_subset_right (by simp)
        rw [Real.volume_real_Ico_of_le hu₀t₂] at h2
        have h3 := ht₂'.trans (min_le_right _ _)
        linarith
      exact (mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 ha.le)).trans (mul_inv_cancel₀ ha.ne').le
    have hdb : ∀ i, ∫ u in (0 : ℝ)..t, dens i u ≤ U / s ^ 2 * (∫ u in (0 : ℝ)..t, Q u i) + 1 := by
      intro i
      have e : (fun u => dens i u) = fun u => U / s ^ 2 * Q u i + (if u ∈ Ico u₀ t₂ then a⁻¹ else 0) := by
        funext u
        simp only [hdens, rf_dens, hQdef, Finset.sum_filter, Finset.sum_singleton]
      have hi2 : IntervalIntegrable (fun u => if u ∈ Ico u₀ t₂ then a⁻¹ else (0 : ℝ)) volume 0 t :=
        (cp_PC_ite_Ico u₀ t₂ (cp_PC_const (t := t) a⁻¹)).intervalIntegrable_of le_rfl ht0 le_rfl
      rw [e, intervalIntegral.integral_add ((hQI i).const_mul _) hi2, intervalIntegral.integral_const_mul]
      exact add_le_add le_rfl hind
    have hterm : ∀ i ∈ A, (∫ u in (0 : ℝ)..t, lam * rf_L D.ε A D.γ i u * dens i u) +
        ∑ τ ∈ ({0} : Finset ℕ).image (fun _ => u₀) ∪ ({0} : Finset ℕ).image (fun _ => t₂), lam * rf_L D.ε A D.γ i τ ≤
        κ * (U / s ^ 2) * (∫ u in (0 : ℝ)..t, Q u i) + 3 * κ := by
      intro i _
      have h1 : ∫ u in (0 : ℝ)..t, lam * rf_L D.ε A D.γ i u * dens i u ≤ κ * (∫ u in (0 : ℝ)..t, dens i u) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on ht0 (hLdI i) ((hdI i).const_mul _)
          (fun u _ => mul_le_mul_of_nonneg_right (hrow i u) (hd0 i u))
      have h2 : ∑ τ ∈ ({0} : Finset ℕ).image (fun _ => u₀) ∪ ({0} : Finset ℕ).image (fun _ => t₂),
          lam * rf_L D.ε A D.γ i τ ≤ 2 * κ := by
        refine (Finset.sum_le_card_nsmul _ _ κ fun τ _ => hrow i τ).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hκ0
        simp only [Finset.image_singleton]
        exact_mod_cast (Finset.card_union_le _ _).trans (by simp)
      have h3 := mul_le_mul_of_nonneg_left (hdb i) hκ0
      have e : κ * (U / s ^ 2 * (∫ u in (0 : ℝ)..t, Q u i) + 1) =
          κ * (U / s ^ 2) * (∫ u in (0 : ℝ)..t, Q u i) + κ := by ring
      linarith
    unfold rf_R
    rw [← hsdef, hPU, hPε, ← hlamdef]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun i _ => hQI i,
      ← hIdef, Finset.sum_const, nsmul_eq_mul]
    refine add_le_add (le_of_eq (by ring)) ?_
    have := mul_le_mul_of_nonneg_right hAk (by positivity : (0:ℝ) ≤ 3 * κ)
    linarith
  -- absorption
  have hIb : I ≤ 10 * C * logScale N ^ 2 * Z := by
    have hc0 : 0 ≤ C * logScale N ^ 2 := mul_nonneg hC.le (sq_nonneg _)
    have h1 : I ≤ (C * logScale N ^ 2 * κ) * I + C * logScale N ^ 2 * (Z * (2 + 3 * κ)) := by
      refine key.trans ?_
      have h2 := mul_le_mul_of_nonneg_left hR (div_nonneg (sq_nonneg s) hU.le)
      have e : s ^ 2 / U * (κ * (U / s ^ 2 * I) + 3 * D.k * κ) = κ * I + Z * (3 * κ) := by
        have hsne : s ≠ 0 := fun h => by rw [h] at hspos; simp at hspos
        have hUne : U ≠ 0 := hU.ne'
        rw [hZdef]; field_simp
      rw [e] at h2
      refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by positivity)))
        hc0).trans (le_of_eq ?_)
      rw [hZdef]; push_cast; ring
    have h3 : C * logScale N ^ 2 * κ ≤ 1 / 2 := by
      have h4 := habs N (by omega)
      have h5 : (N : ℝ) ^ (1 / 100000 : ℝ) * y = 1 := by
        rw [hydef, ← Real.rpow_add hx]; simp
      have h6 := mul_le_mul_of_nonneg_right h4 hy0
      rw [h5] at h6
      have h7 := mul_le_mul_of_nonneg_left hκy hc0
      linarith
    have h8 := cp_cap_absorb hI0 h3 h1
    refine h8.trans ?_
    have h9 : Z * (2 + 3 * κ) ≤ Z * 5 := mul_le_mul_of_nonneg_left (by linarith [hκy.trans hy1]) hZ0
    have := mul_le_mul_of_nonneg_left h9 hc0
    linarith
  -- the left side
  set G : cp_Lat → ℝ → ℝ := fun e u => ∑ i ∈ (H.cur D u).filter (fun i => D.r u i (j e) ≤ D.bj (j e) ∧
      U / 2 ≤ ‖(D.γ u i).2 - (D.bar u (j e)).2‖ ∧ ‖(D.γ u i).2 - (D.bar u (j e)).2‖ ≤ 2 * U ∧
      ∀ c : Fin 3, ⌊((D.γ u i).1 c - (u - u₀) * (D.γ u i).2 c) / (a * sc eW N)⌋ = e.1 c ∧
        ⌊(D.γ u i).2 c / sc eW N⌋ = e.2 c), D.F u i (j e) with hGdef
  set τ : cp_Lat → ℝ := fun e => min t₂ (max u₀ (H.entry D (j e))) with hτdef
  have hτ1 : ∀ e, u₀ ≤ τ e := fun e => le_min hu₀t₂ (le_max_left _ _)
  have hτ2 : ∀ e, τ e ≤ t₂ := fun e => min_le_left _ _
  have hτlt : ∀ e u, u₀ < u → u < τ e → u < H.entry D (j e) ∧ u < t₂ := by
    intro e u h1 h2
    have h3 := lt_min_iff.1 h2
    refine ⟨?_, h3.1⟩
    rcases lt_max_iff.1 h3.2 with h | h
    · exact absurd h (not_lt.2 h1.le)
    · exact h
  have hC1e : 0 ≤ C₁ * Real.exp 2 := mul_nonneg hC₁ (Real.exp_pos 2).le
  have hzero : ∀ e ∈ 𝒞, e ∉ 𝒞' → ∫ u in u₀..(τ e), G e u = 0 := by
    intro e he he'
    have h0 : ∀ u ∈ Ioo u₀ (τ e), G e u = 0 := by
      intro u hu
      obtain ⟨h1, h2⟩ := hτlt e u hu.1 hu.2
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨hic, hcond⟩ := Finset.mem_filter.1 hi
      refine absurd ?_ he'
      rw [h𝒞']
      exact Finset.mem_filter.2 ⟨he, u, ⟨hu.1.le, h2.le⟩, h1, i, hic, hcond⟩
    rw [intervalIntegral.integral_of_le (hτ1 e), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero h0
  set S := 𝒞'.filter (fun e => IntervalIntegrable (G e) volume u₀ (τ e)) with hSdef
  have hsum : ∑ e ∈ 𝒞, ∫ u in u₀..(τ e), G e u = ∑ e ∈ S, ∫ u in u₀..(τ e), G e u := by
    refine (Finset.sum_subset (fun e he => hmem' e (Finset.mem_filter.1 he).1) fun e he heS => ?_).symm
    by_cases he' : e ∈ 𝒞'
    · exact intervalIntegral.integral_undef fun h => heS (Finset.mem_filter.2 ⟨he', h⟩)
    · exact hzero e he he'
  have hind : ∀ e ∈ S, IntervalIntegrable ({x | x ≤ τ e}.indicator (G e)) volume u₀ t₂ := by
    intro e he
    have hi := (Finset.mem_filter.1 he).2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hτ1 e)] at hi
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu₀t₂]
    have hm : MeasurableSet {x : ℝ | x ≤ τ e} := measurableSet_Iic
    rw [IntegrableOn, integrable_indicator_iff hm, IntegrableOn, Measure.restrict_restrict hm]
    have e1 : {x : ℝ | x ≤ τ e} ∩ Ioc u₀ t₂ = Ioc u₀ (τ e) := by
      ext x
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans (hτ2 e)⟩
    rw [e1]; exact hi
  have hstep : ∑ e ∈ S, ∫ u in u₀..(τ e), G e u =
      ∫ u in u₀..t₂, ∑ e ∈ S, {x | x ≤ τ e}.indicator (G e) u := by
    rw [intervalIntegral.integral_finsetSum hind]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact (intervalIntegral.integral_indicator ⟨hτ1 e, hτ2 e⟩).symm
  have hQS' : IntervalIntegrable (fun u => ∑ i ∈ A, Q u i) volume u₀ t₂ := by
    refine hQS.mono_set ?_
    rw [uIcc_of_le hu₀t₂, uIcc_of_le ht0]
    exact Icc_subset_Icc hu₀ ht₂t
  have hpt : ∀ u, u ∈ Ioo u₀ t₂ → (∀ e ∈ S, u ≠ τ e) →
      ∑ e ∈ S, {x | x ≤ τ e}.indicator (G e) u ≤ C₁ * Real.exp 2 * ∑ i ∈ A, Q u i := by
    intro u hu hne
    set h : cp_Lat → Fin N → ℝ := fun e i => if (∀ c : Fin 3,
        ⌊((D.γ u i).1 c - (u - u₀) * (D.γ u i).2 c) / (a * sc eW N)⌋ = e.1 c) ∧
        (∀ c : Fin 3, ⌊(D.γ u i).2 c / sc eW N⌋ = e.2 c) then
          charge N * ‖coreForce ζ D.ε ((D.γ u i).1 - X e u)‖ else 0 with hhdef
    have hh0 : ∀ e i, 0 ≤ h e i := fun e i => by
      simp only [hhdef]
      split_ifs
      · exact mul_nonneg hcharge.le (norm_nonneg _)
      · exact le_rfl
    have h1 : ∀ e ∈ S, {x | x ≤ τ e}.indicator (G e) u ≤ ∑ i ∈ A, h e i := by
      intro e he
      have he' := (Finset.mem_filter.1 he).1
      by_cases hle : u ≤ τ e
      · rw [Set.indicator_of_mem (s := {x | x ≤ τ e}) hle]
        have hlt : u < τ e := lt_of_le_of_ne hle (hne e he)
        obtain ⟨hent, -⟩ := hτlt e u hu.1 hlt
        have hcur : H.cur D u ⊆ A := mk_cur_sub D H hH hP.1 (lt_of_lt_of_le hu.2 ht₂t)
        have hX := (hsrcX e he' u ⟨hu.1.le, hu.2.le⟩ hent).1
        simp only [hGdef]
        refine (Finset.sum_le_sum (g := fun i => h e i) fun i hi => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => h e i)
            (fun i hi => hcur (Finset.mem_filter.1 hi).1) fun i _ _ => hh0 e i)
        obtain ⟨-, -, -, -, hfl⟩ := Finset.mem_filter.1 hi
        have e1 : D.F u i (j e) = h e i := by
          simp only [hhdef]
          rw [ite_eq_left ⟨fun c => (hfl c).1, fun c => (hfl c).2⟩, hX]
          unfold Block.F Sparse.pairF
          rw [hζD]
        exact e1.le
      · rw [Set.indicator_of_notMem (s := {x | x ≤ τ e}) hle]
        exact Finset.sum_nonneg fun i _ => hh0 e i
    refine (Finset.sum_le_sum h1).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun e => ∑ i ∈ A, h e i) (Finset.filter_subset _ _)
      fun e _ _ => Finset.sum_nonneg fun i _ => hh0 e i).trans ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact cp_cap_point (ζ := ζ) (ε := D.ε) (q := charge N) (s := s) (w := sc eW N) (u₀ := u₀) (a := a)
      (t₂ := t₂) (u := u) hε hcharge.le hs2 hW ha hC₁ (hcore D.ε hε
        (by
          have e : D.ε = coreRadius D.β N := rfl
          rw [e, coreRadius]
          exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)))
      𝒞' (fun e => X e) (D.γ u i).1 (D.γ u i).2 ⟨hu.1.le, hu.2⟩
  have hmono : ∫ u in u₀..t₂, ∑ e ∈ S, {x | x ≤ τ e}.indicator (G e) u ≤
      ∫ u in u₀..t₂, C₁ * Real.exp 2 * ∑ i ∈ A, Q u i := by
    refine intervalIntegral.integral_mono_ae_restrict hu₀t₂ ?_ (hQS'.const_mul _) ?_
    · have := IntervalIntegrable.sum S (f := fun e => {x | x ≤ τ e}.indicator (G e)) hind
      simpa only [Finset.sum_fn] using this
    · have hcount : ((insert u₀ (insert t₂ (S.image τ)) : Finset ℝ) : Set ℝ).Countable :=
        (insert u₀ (insert t₂ (S.image τ))).countable_toSet
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      filter_upwards [hcount.ae_notMem volume] with u hu huI
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert] at hu
      have h1 : u ≠ u₀ := fun h => hu (Or.inl h)
      have h2 : u ≠ t₂ := fun h => hu (Or.inr (Or.inl h))
      refine hpt u ⟨lt_of_le_of_ne huI.1 (Ne.symm h1), lt_of_le_of_ne huI.2 h2⟩ fun e he h => ?_
      exact hu (Or.inr (Or.inr (h ▸ Finset.mem_image_of_mem _ he)))
  have hfinal : ∑ e ∈ 𝒞, ∫ u in u₀..(τ e), G e u ≤ C₁ * Real.exp 2 * I := by
    rw [hsum, hstep]
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hC1e
    exact intervalIntegral.integral_mono_interval hu₀ hu₀t₂ ht₂t
      (ae_of_all _ fun u => Finset.sum_nonneg fun i _ => hQ0 u i) hQS
  change ∑ e ∈ 𝒞, U / (charge N / D.ε) * (∫ u in u₀..(τ e), G e u) ≤ _
  rw [← Finset.mul_sum, ← hs2]
  have h1 := mul_le_mul_of_nonneg_left (hfinal.trans (mul_le_mul_of_nonneg_left hIb hC1e))
    (div_nonneg hU.le (sq_nonneg s))
  refine h1.trans ?_
  have e : U / s ^ 2 * (C₁ * Real.exp 2 * (10 * C * logScale N ^ 2 * Z)) =
      (10 * C * C₁ * Real.exp 2) * logScale N ^ 2 * D.k := by
    have hsne : s ≠ 0 := fun h => by rw [h] at hspos; simp at hspos
    have hUne : U ≠ 0 := hU.ne'
    rw [hZdef]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (by linarith)

end ChaosF.Proofs
