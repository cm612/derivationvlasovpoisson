module
public import ThermalChaos.Partition.Repulsion.Laws

/-! Energy part of `Partition/Repulsion.lean`: energy conservation along survival, the
distance bound on the live flow, the Hamiltonian bounds, `repel_energy_bound`, `repel_global`. -/

@[expose] public section
namespace ThermalChaos.PartitionProofs
open ThermalChaos MeasureTheory InformationTheory Set
open scoped ENNReal
set_option linter.style.haveILetI false

theorem flow_energy_const (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (hN : 2 ≤ N)
    (Z : Config g N) (t : ℝ) (h : survives g s t Z) :
    hamiltonian g s (liveFlow g s t Z) = hamiltonian g s Z :=
  FlowProofs.flow_energy_const g hg s t Z h

/-- Plan form of `live_distinct`; the extra hypothesis `hg` is needed by the Flow proof
(the plan statement without it was not provable from the Flow block as exported). -/
theorem live_distinct (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (Z : Config g N)
    (t : ℝ) (h : survives g s t Z) : ∀ i j : Fin N, i ≠ j →
      (liveFlow g s t Z i).1.val - (liveFlow g s t Z j).1.val ∉ singularSet g := by
  intro i j hij hc
  exact FlowProofs.live_distinct g hg s t Z h i j hij hc

theorem re_live_distance_eq (g : Geometry) (s : Sign) {N : ℕ} (Z : Config g N) (t : ℝ)
    (i j : Fin N) :
    distance g (liveLift g s t Z i).1 (liveLift g s t Z j).1 =
      distance g (liveFlow g s t Z i).1.val (liveFlow g s t Z j).1.val :=
  ((geometry_facts.2.2.2.2.2.2.2.2.2.2.2.1) g _ _).symm

theorem re_sum_ge (N : ℕ) (s : Finset (Fin N)) (φ : Fin N → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j ∈ s, -c ≤ φ j) : -(c * N) ≤ ∑ j ∈ s, φ j := by
  have h1 := Finset.card_nsmul_le_sum s φ (-c) h
  have h2 : s.card ≤ N := by simpa using Finset.card_le_univ s
  have h2' : (s.card : ℝ) ≤ N := by exact_mod_cast h2
  have h3 := mul_le_mul_of_nonneg_left h2' hc
  simp only [nsmul_eq_mul] at h1
  linarith

theorem re_pair_le (N : ℕ) (hN : 1 ≤ N) (f : Fin N → Fin N → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ i j, i < j → -c ≤ f i j) (a b : Fin N) (hab : a < b) :
    f a b ≤ (∑ i, ∑ j ∈ Finset.Ioi i, f i j) + 2 * c * N * N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hrow : ∀ i, -(c * N) ≤ ∑ j ∈ Finset.Ioi i, f i j := fun i =>
    re_sum_ge N _ (f i) c hc (fun j hj => hf i j (Finset.mem_Ioi.1 hj))
  have e1 : f a b + ∑ x ∈ (Finset.Ioi a).erase b, f a x = ∑ x ∈ Finset.Ioi a, f a x :=
    Finset.add_sum_erase _ _ (Finset.mem_Ioi.2 hab)
  have e2 : (∑ j ∈ Finset.Ioi a, f a j) + ∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.Ioi i, f i j
      = ∑ i, ∑ j ∈ Finset.Ioi i, f i j :=
    Finset.add_sum_erase _ (fun i => ∑ j ∈ Finset.Ioi i, f i j) (Finset.mem_univ a)
  have hlow_er : -(c * N) ≤ ∑ x ∈ (Finset.Ioi a).erase b, f a x :=
    re_sum_ge N _ (f a) c hc (fun j hj => hf a j (Finset.mem_Ioi.1 (Finset.mem_of_mem_erase hj)))
  have hrest : -((c * N) * N) ≤ ∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.Ioi i, f i j :=
    re_sum_ge N _ (fun i => ∑ j ∈ Finset.Ioi i, f i j) (c * N) (by positivity)
      (fun i _ => hrow i)
  have hcN : 0 ≤ c * N := by positivity
  have hsq : 0 ≤ c * N * N := by positivity
  nlinarith [hrow a]

theorem re_green_sum_shift (g : Geometry) (x y : Pos) : distance g (x - y) 0 = distance g x y := by
  cases g <;> simp [distance]

theorem re_nearRep_sub_mem (x : Pos) : x - nearRepresentative x ∈ lattice := by
  intro i
  exact ⟨⌊x i + 1/2⌋, by simp [nearRepresentative]⟩

theorem re_green_lower (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, ∀ x : Pos, x ∉ singularSet g → 1 / distance g x 0 - C ≤ green g x := by
  cases g with
  | trap ω =>
    refine ⟨0, fun x _ => ?_⟩
    simp [distance, green, invRadius]
  | torus =>
    obtain ⟨C0, hC0, -, -, -, hlow, -⟩ := green_bounds .torus hg
    obtain ⟨hspec, -⟩ := torusGreen_facts
    obtain ⟨R, hR0, hR1, h, hhC, hsing⟩ := hspec.singular
    obtain ⟨Ch, hCh⟩ := (isCompact_closedBall (0 : Pos) R).exists_bound_of_continuousOn
      hhC.continuous.continuousOn
    have hChn : 0 ≤ Ch := le_trans (norm_nonneg _) (hCh 0 (by simp [hR0.le]))
    have hR' : 0 < 1 / R := by positivity
    refine ⟨C0 + 1 / R + Ch, fun x hx => ?_⟩
    have hgx : green .torus x = torusGreen x := rfl
    have hd : distance .torus x 0 = ‖nearRepresentative x‖ := by simp [distance]
    have hgx0 : -C0 ≤ green .torus x := (hlow x hx).1
    by_cases hdR : R ≤ distance .torus x 0
    · have h1 : 1 / distance .torus x 0 ≤ 1 / R := one_div_le_one_div_of_le hR0 hdR
      linarith
    · push_neg at hdR
      have hz : x - 0 ∈ singularSet .torus → False := fun hc => hx (by simpa using hc)
      have hdpos : 0 < distance .torus x 0 := by
        rcases (geometry_facts.2.2.2.2.2.2.2.1 .torus x 0).1.eq_or_lt with h0 | h0
        · exact absurd ((geometry_facts.2.2.2.2.2.2.2.1 .torus x 0).2.2.1 h0.symm) hz
        · exact h0
      have hkper := hspec.periodic (nearRepresentative x) (x - nearRepresentative x)
        (re_nearRep_sub_mem x)
      have e : nearRepresentative x + (x - nearRepresentative x) = x := by abel
      rw [e] at hkper
      have hzn : ‖nearRepresentative x‖ = distance .torus x 0 := hd.symm
      have hzR : nearRepresentative x ∈ Metric.closedBall (0 : Pos) R := by
        rw [mem_closedBall_zero_iff, hzn]; exact hdR.le
      have hbd := abs_le.1 (by simpa [Real.norm_eq_abs] using hCh _ hzR)
      have hsz := hsing (nearRepresentative x) (by rw [hzn]; exact hdpos) (by rw [hzn]; exact hdR)
      rw [hgx, hkper, hsz]
      unfold invRadius
      rw [hzn]
      have : 0 ≤ 1 / R := by positivity
      linarith [hbd.1, hbd.2, one_div (distance .torus x 0)]

theorem re_hamiltonian_bounds (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ Z : Config g N,
      (∀ i j : Fin N, i ≠ j → (Z i).1.val - (Z j).1.val ∉ singularSet g) →
      (∑ i, ‖(Z i).2‖^2 / 2 ≤ hamiltonian g .repel Z + C * N) ∧
      ∀ i j : Fin N, i ≠ j →
        (distance g (Z i).1.val (Z j).1.val)⁻¹ ≤ C * (1 + N * (hamiltonian g .repel Z + C * N)) := by
  obtain ⟨C0, hC0, -, -, hev, hlow, -⟩ := green_bounds g hg
  obtain ⟨C1, hC1⟩ := re_green_lower g hg
  have hWn : ∀ x : Pos, 0 ≤ W g x := by
    intro x; cases g <;> simp only [W] <;> positivity
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max (max 1 C1) (2 * C0) := ⟨_, rfl⟩
  have hC1' : 1 ≤ C := by rw [hCdef]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hCC1 : C1 ≤ C := by rw [hCdef]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hCC0 : 2 * C0 ≤ C := by rw [hCdef]; exact le_max_right _ _
  refine ⟨C, by linarith, ?_⟩
  intro N hN Z hdist
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : 1 ≤ N := by omega
  -- the pair sum and the identity for the Hamiltonian
  have hrow : ∀ i : Fin N, -(C0 * N) ≤ ∑ j ∈ Finset.Ioi i,
      green g ((Z i).1.val - (Z j).1.val) := fun i =>
    re_sum_ge N _ (fun j => green g ((Z i).1.val - (Z j).1.val)) C0 hC0.le
      (fun j hj => (hlow _ (hdist i j (ne_of_lt (Finset.mem_Ioi.1 hj)))).1)
  have hTlow : -(C0 * N * N) ≤ ∑ i, ∑ j ∈ Finset.Ioi i, green g ((Z i).1.val - (Z j).1.val) := by
    have := re_sum_ge N Finset.univ (fun i => ∑ j ∈ Finset.Ioi i, green g ((Z i).1.val - (Z j).1.val))
      (C0 * N) (by positivity) (fun i _ => hrow i)
    linarith
  have hid : hamiltonian g .repel Z = (∑ i, ‖(Z i).2‖^2 / 2) + (∑ i, W g (Z i).1.val)
      + (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, green g ((Z i).1.val - (Z j).1.val) := by
    unfold hamiltonian
    rw [Finset.sum_add_distrib]
    simp only [Sign.val, q]
    have : ∀ i : Fin N, ‖(Z i).2‖^2 / 2 + W g (Z i).1.val = ‖(Z i).2‖^2 / 2 + W g (Z i).1.val := fun _ => rfl
    ring
  have hWsum : 0 ≤ ∑ i, W g (Z i).1.val := Finset.sum_nonneg (fun i _ => hWn _)
  have hKsum : 0 ≤ ∑ i, ‖(Z i).2‖^2 / 2 := Finset.sum_nonneg (fun i _ => by positivity)
  have hNinv : (N : ℝ)⁻¹ * (-(C0 * N * N)) = -(C0 * N) := by field_simp
  have hNT : (N : ℝ)⁻¹ * (-(C0 * N * N)) ≤ (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
      green g ((Z i).1.val - (Z j).1.val) :=
    mul_le_mul_of_nonneg_left hTlow (by positivity)
  -- part 1: kinetic energy bound
  have hK : ∑ i, ‖(Z i).2‖^2 / 2 ≤ hamiltonian g .repel Z + C * N := by
    rw [hid]
    have : C0 * N ≤ C * N := mul_le_mul_of_nonneg_right (by linarith) hN0.le
    linarith
  refine ⟨hK, ?_⟩
  set X := hamiltonian g .repel Z + C * N with hX
  have hX0 : 0 ≤ X := le_trans hKsum hK
  have hNX : 0 ≤ (N : ℝ) * X := mul_nonneg hN0.le hX0
  -- part 2: upper bound on each pair term
  have hpair : ∀ a b : Fin N, a < b →
      green g ((Z a).1.val - (Z b).1.val) ≤ N * X := by
    intro a b hab
    have hf : ∀ i j : Fin N, i < j → -C0 ≤ green g ((Z i).1.val - (Z j).1.val) := fun i j hij =>
      (hlow _ (hdist i j (ne_of_lt hij))).1
    have hp := re_pair_le N hN1 (fun i j => green g ((Z i).1.val - (Z j).1.val)) C0 hC0.le hf a b hab
    have hT : ∑ i, ∑ j ∈ Finset.Ioi i, green g ((Z i).1.val - (Z j).1.val) ≤ N * hamiltonian g .repel Z := by
      have h1 : (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, green g ((Z i).1.val - (Z j).1.val) ≤
          hamiltonian g .repel Z := by
        rw [hid]; linarith
      have := mul_le_mul_of_nonneg_left h1 hN0.le
      rw [← mul_assoc, mul_inv_cancel₀ hN0.ne', one_mul] at this
      exact this
    have h2 : 2 * C0 * N * N ≤ C * N * N := by
      have : 0 ≤ (N:ℝ) * N := by positivity
      nlinarith
    rw [hX]
    nlinarith
  intro i j hij
  have hdij := hdist i j hij
  have hl := hC1 _ hdij
  rw [re_green_sum_shift] at hl
  rw [inv_eq_one_div]
  have hgij : green g ((Z i).1.val - (Z j).1.val) ≤ N * X := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hpair i j h
    · have e : (Z i).1.val - (Z j).1.val = -((Z j).1.val - (Z i).1.val) := (neg_sub _ _).symm
      rw [e, hev]
      exact hpair j i h
  have hNX' : 0 ≤ (C - 1) * ((N : ℝ) * X) := mul_nonneg (by linarith) hNX
  have hdist_bound : (distance g (Z i).1.val (Z j).1.val)⁻¹ ≤ C1 + N * X := by
    rw [inv_eq_one_div]; linarith
  have : C1 + N * X ≤ C * (1 + N * X) := by nlinarith
  linarith

theorem repel_energy_bound_proof (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (Z : Config g N) (t : ℝ), 0 ≤ t →
      survives g .repel t Z →
        (∑ i, ‖(liveFlow g .repel t Z i).2‖^2 / 2 ≤ hamiltonian g .repel Z + C * N) ∧
        ∀ i j : Fin N, i ≠ j →
          (distance g (liveFlow g .repel t Z i).1.val (liveFlow g .repel t Z j).1.val)⁻¹ ≤
            C * (1 + N * (hamiltonian g .repel Z + C * N)) := by
  obtain ⟨C, hC, hb⟩ := re_hamiltonian_bounds g hg
  refine ⟨C, hC, fun N hN Z t _ hs => ?_⟩
  have := hb N hN (liveFlow g .repel t Z) (live_distinct g hg .repel Z t hs)
  rwa [flow_energy_const g hg .repel hN Z t hs] at this

theorem repel_global_proof (g : Geometry) (hg : ValidGeometry g) (N : ℕ) (hN : 2 ≤ N) :
    ∀ Z : Config g N, distinct g (fun i => lift g (Z i)) → lifetime g .repel Z = ⊤ := by
  intro Z hZ
  by_contra hfin
  obtain ⟨C, hC, hb⟩ := repel_energy_bound_proof g hg
  set K : ℝ := C * (1 + N * (hamiltonian g .repel Z + C * N)) with hK
  obtain ⟨t, hs, i, j, hij, hd⟩ := finite_lifetime_close g hg .repel N hN Z hZ
    (lt_top_iff_ne_top.2 hfin) (1 / (|K| + 1)) (by positivity)
  rw [re_live_distance_eq] at hd
  have hinv := (hb N hN Z t hs.1 hs).2 i j hij
  have hpos : 0 < distance g (liveFlow g .repel t Z i).1.val (liveFlow g .repel t Z j).1.val := by
    have hgeo := geometry_facts.2.2.2.2.2.2.2.1 g (liveFlow g .repel t Z i).1.val
      (liveFlow g .repel t Z j).1.val
    rcases hgeo.1.eq_or_lt with h0 | h0
    · exact absurd (hgeo.2.2.1 h0.symm) (live_distinct g hg .repel Z t hs i j hij)
    · exact h0
  have h1 : |K| + 1 < (distance g (liveFlow g .repel t Z i).1.val (liveFlow g .repel t Z j).1.val)⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hpos]; simpa [one_div] using hd
  linarith [le_abs_self K]

end ThermalChaos.PartitionProofs
