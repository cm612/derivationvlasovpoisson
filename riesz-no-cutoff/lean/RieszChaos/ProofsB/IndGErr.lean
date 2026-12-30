module

public import RieszChaos.ProofsB.IndGClos
public import RieszChaos.ProofsB.IndGSum
public import RieszChaos.ProofsB.IndGTel
public import RieszChaos.ProofsB.IndFTail5
public import RieszChaos.ProofsB.MshSSC

@[expose] public section

/-!
# IndG dyadic shell error (`indg_error_bound`)

For `N ≥ 2`, `0 < R ≤ R0 ≤ 1`, the subcritical correction is the finite sum
`P_{N,R} = Σ_{k < n} Λ_{λ_k} ∘ P_{r_k}` over the dyadic radii `r_k = R/2^k`, `k < n`,
where `n = indgIdx g N R` is the least index with `R/2^n ≤ N^{-g}`. The error
`microSubcriticalError` is bounded by `(2A+CB+CD) R^a + (C+1) E(N)`, where
`E(N) = (1 + 2 g log N) N^{-c} + K N^{-(g(3-α)-1)}` does not depend on `R` or `s`.
-/

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- One truncated shell observable at radius `r` (the observable of `indf_shell`). -/
noncomputable def indgShell {N : ℕ} (T α : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (Λ : ℝ → ℝ) (ξ η r : ℝ) : ConfigObservable N :=
  micTruncObs Λ (r ^ (η / 2)) (mshPClamp (N := N) T (r ^ ξ) (shellSymmetrisedKernel α χ r f) Φ)

/-- The conclusions of one shell, for all `N ≥ 2`, flows, and radii `R0 ≥ r ≥ N^{-γ}`. -/
def IndGShell (α T : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (Λ : ℝ → ℝ) (ξ η d c γ R0 C : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ S : ℝ → Config N → Config N, IsRieszParticleFlow α S →
    ∀ r : ℝ, 0 < r → r ≤ R0 → (N : ℝ) ^ (-γ) ≤ r → ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∀ Z : Config N, |indgShell (N := N) T α χ f Φ Λ ξ η r s Z| ≤ 2 * r ^ (η / 2)) ∧
      SmoothSymmetricCorrection T S (indgShell (N := N) T α χ f Φ Λ ξ η r) ∧
      MicroIntegrable T f S (indgShell (N := N) T α χ f Φ Λ ξ η r)
        (shellSymmetrisedKernel α χ r f) s ∧
      configL1Norm f s (fun Z : Config N =>
        particleTransportDerivative T S (indgShell (N := N) T α χ f Φ Λ ξ η r) s Z +
          pairKernelAverage (shellSymmetrisedKernel α χ r f s) Z) ≤
        C * (r ^ (d - ξ / 2) + (N : ℝ) ^ (-c) + r)

/-- The dyadic shell sum, zero outside `2 ≤ N`, `0 < R ≤ R0`. -/
noncomputable def indgP (T α : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (Λ : ℝ → ℝ) (ξ η g R0 : ℝ) (N : ℕ) (R : ℝ) :
    ConfigObservable N :=
  if 2 ≤ N ∧ 0 < R ∧ R ≤ R0 then
    fun s Z => ∑ k ∈ Finset.range (indgIdx g N R),
      indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k) s Z
  else fun _ _ => 0

theorem indgP_pos {T α : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {Λ : ℝ → ℝ} {ξ η g R0 : ℝ} {N : ℕ} {R : ℝ} (h : 2 ≤ N ∧ 0 < R ∧ R ≤ R0) :
    indgP T α χ f Φ Λ ξ η g R0 N R = fun s Z => ∑ k ∈ Finset.range (indgIdx g N R),
      indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k) s Z := by
  unfold indgP
  rw [if_pos h]

/-- The constant `(1 - 2^{-p})⁻¹` is positive for `p > 0`. -/
theorem indg_geomConst_pos {p : ℝ} (hp : 0 < p) : 0 < (1 - 1 / (2 : ℝ) ^ p)⁻¹ := by
  have h1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  have h2 : 1 / (2 : ℝ) ^ p < 1 := (div_lt_one (by positivity)).mpr h1
  exact inv_pos.mpr (by linarith)

/-- Tail power bound: `N · K r^x ≤ K N^{-(gx-1)}` for `0 ≤ r ≤ N^{-g}`. -/
theorem indg_tail_pow {N K g x r : ℝ} (hN0 : 0 < N) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hrN : r ≤ N ^ (-g)) (hx : 0 ≤ x) :
    N * (K * r ^ x) ≤ K * N ^ (-(g * x - 1)) := by
  have h1 : r ^ x ≤ N ^ (-(g * x)) := by
    calc r ^ x ≤ (N ^ (-g)) ^ x := Real.rpow_le_rpow hr hrN hx
      _ = N ^ (-(g * x)) := by rw [← Real.rpow_mul hN0.le]; ring_nf
  have h2 : N * N ^ (-(g * x)) = N ^ (-(g * x - 1)) := by
    rw [show -(g * x - 1) = 1 + -(g * x) by ring, Real.rpow_add hN0, Real.rpow_one]
  calc N * (K * r ^ x) ≤ N * (K * N ^ (-(g * x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hK) hN0.le
    _ = K * (N * N ^ (-(g * x))) := by ring
    _ = K * N ^ (-(g * x - 1)) := by rw [h2]

/-- Dyadic radii of the shell sum: positivity, bound by `R0`, and the lower bound `N^{-γ}`. -/
theorem indg_radii {N : ℕ} {R R0 g γ : ℝ} (hN : 2 ≤ N) (hR : 0 < R) (hR0 : R ≤ R0)
    (hgγ : g < γ) {k : ℕ} (hk : k < indgIdx g N R) :
    0 < R / 2 ^ k ∧ R / 2 ^ k ≤ R0 ∧ (N : ℝ) ^ (-γ) ≤ R / 2 ^ k := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hpos : 0 < R / 2 ^ k := by positivity
  have hle : R / 2 ^ k ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
  refine ⟨hpos, hle.trans hR0, ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans
    (indg_idx_not_le hk).le

/-- **The dyadic shell error.** Deterministic bound for fixed `N ≥ 2`, `R ∈ (0, R0]`, and
`s ∈ [0,T]`. -/
theorem indg_error_bound {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {Λ : ℝ → ℝ} {ξ η d c γ g R0 C K : ℝ} {N : ℕ} {R s : ℝ}
    {S : ℝ → Config N → Config N}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hN : 2 ≤ N) (hS : IsRieszParticleFlow α S)
    (hshell : IndGShell α T χ f Φ Λ ξ η d c γ R0 C)
    (hKt : ∀ R' : ℝ, 0 < R' → ∀ s' ∈ profileTimeInterval T, ∀ N' : ℕ,
      Integrable (fun Z : Config N' => pairKernelAverage
          (fun z z' => bKernel (linearisedKernel α f) s' z z' -
            bKernel (regularisedLinearisedKernel α χ R' f) s' z z') Z) (productLaw f s' N') ∧
      configL1Norm f s' (fun Z : Config N' => pairKernelAverage
          (fun z z' => bKernel (linearisedKernel α f) s' z z' -
            bKernel (regularisedLinearisedKernel α χ R' f) s' z z') Z) ≤
        (N' : ℝ) * (K * R' ^ (3 - α)))
    (hK0 : 0 ≤ K) (hC : 0 ≤ C) (hα2 : α ≤ 2) (hdα : d ≤ 2 - α) (hd : 0 < d)
    (hξ0 : 0 < ξ) (hξd : ξ < 2 * d) (hη : 0 < η) (hc : 0 < c)
    (hg : 0 < g) (hgγ : g < γ)
    (hR01 : R0 ≤ 1) (hR : 0 < R) (hRR0 : R ≤ R0) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    microSubcriticalError α T f χ S (indgP T α χ f Φ Λ ξ η g R0 N R) R s ≤
      (2 * (1 - 1 / (2 : ℝ) ^ (η / 2))⁻¹ + C * (1 - 1 / (2 : ℝ) ^ (d - ξ / 2))⁻¹ +
          C * (1 - 1 / (2 : ℝ))⁻¹) * R ^ (min (η / 2) (min (d - ξ / 2) 1)) +
        (C + 1) * ((1 + 2 * g * Real.log N) * (N : ℝ) ^ (-c) +
          K * (N : ℝ) ^ (-(g * (3 - α) - 1))) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hR1 : R ≤ 1 := hRR0.trans hR01
  have hs' : s ∈ profileTimeInterval T :=
    Set.Icc_subset_Icc le_rfl (by linarith [hs.2]) hs
  have hbase' := hbase
  -- the index and its bounds
  have hmem : R / 2 ^ indgIdx g N R ≤ (N : ℝ) ^ (-g) := indg_idx_mem (by omega) hR
  have hnle : (indgIdx g N R : ℝ) ≤ 1 + 2 * g * Real.log N :=
    indg_idx_le_log (by omega) hR hR1 hg
  -- the shell hypotheses at the dyadic radii
  have hsh : ∀ k < indgIdx g N R,
      (∀ Z : Config N, |indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k) s Z| ≤
        2 * (R / 2 ^ k) ^ (η / 2)) ∧
      SmoothSymmetricCorrection T S (indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k)) ∧
      MicroIntegrable T f S (indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k))
        (shellSymmetrisedKernel α χ (R / 2 ^ k) f) s ∧
      configL1Norm f s (fun Z : Config N =>
        particleTransportDerivative T S (indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k)) s Z +
          pairKernelAverage (shellSymmetrisedKernel α χ (R / 2 ^ k) f s) Z) ≤
        C * ((R / 2 ^ k) ^ (d - ξ / 2) + (N : ℝ) ^ (-c) + R / 2 ^ k) := by
    intro k hk
    obtain ⟨h0, h1, h2⟩ := indg_radii hN hR hRR0 hgγ hk
    exact hshell N hN S hS _ h0 h1 h2 s hs
  -- the telescoping identity for the kernel
  have hkerF : (fun z z' => bKernel (linearisedKernel α f) s z z' -
      bKernel (regularisedLinearisedKernel α χ R f) s z z') =
      (fun z z' => ∑ k ∈ Finset.range (indgIdx g N R),
          shellSymmetrisedKernel α χ (R / 2 ^ k) f s z z' +
        (bKernel (linearisedKernel α f) s z z' -
          bKernel (regularisedLinearisedKernel α χ (R / 2 ^ indgIdx g N R) f) s z z')) := by
    funext z z'
    exact indg_tel_kernel hbase hα hχ hR _ hs' z z'
  -- the observable identity inside the error
  have hpt_eq : (fun Z : Config N => particleTransportDerivative T S
        (indgP T α χ f Φ Λ ξ η g R0 N R) s Z + pairKernelAverage
        (fun z z' => bKernel (linearisedKernel α f) s z z' -
          bKernel (regularisedLinearisedKernel α χ R f) s z z') Z) =
      (fun Z : Config N => particleTransportDerivative T S
        (fun r Z' => ∑ k ∈ Finset.range (indgIdx g N R),
          indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k) r Z') s Z +
        pairKernelAverage (fun z z' => ∑ k ∈ Finset.range (indgIdx g N R),
          shellSymmetrisedKernel α χ (R / 2 ^ k) f s z z' +
        (bKernel (linearisedKernel α f) s z z' -
          bKernel (regularisedLinearisedKernel α χ (R / 2 ^ indgIdx g N R) f) s z z')) Z) := by
    rw [indgP_pos ⟨hN, hR, hRR0⟩, hkerF]
  -- the L¹ residual, through the summed micro-integrability lemma
  have hae : ∀ᵐ Z ∂(productLaw f s N), IsCollisionFree Z :=
    indg_ae_collisionFree hbase hs' N
  have hP : ∀ k < indgIdx g N R,
      TransportDifferentiable T S (indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k)) :=
    fun k hk => (hsh k hk).2.1.transport
  have hMI : ∀ k < indgIdx g N R, MicroIntegrable T f S
      (indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k))
      (shellSymmetrisedKernel α χ (R / 2 ^ k) f) s :=
    fun k hk => (hsh k hk).2.2.1
  have hq : Integrable (fun Z : Config N => pairKernelAverage
      (fun z z' => bKernel (linearisedKernel α f) s z z' -
        bKernel (regularisedLinearisedKernel α χ (R / 2 ^ indgIdx g N R) f) s z z') Z)
      (productLaw f s N) :=
    (hKt (R / 2 ^ indgIdx g N R) (div_pos hR (by positivity)) s hs' N).1
  have hY := (hKt (R / 2 ^ indgIdx g N R) (div_pos hR (by positivity)) s hs' N).2
  have hL1 := indg_L1_sum (T := T) (s := s) (f := f) (S := S) (indgIdx g N R)
    (fun k => indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k))
    (fun k => shellSymmetrisedKernel α χ (R / 2 ^ k) f)
    (fun r z z' => bKernel (linearisedKernel α f) r z z' -
        bKernel (regularisedLinearisedKernel α χ (R / 2 ^ indgIdx g N R) f) r z z')
    hs' hae hP hMI hq
    (fun k => C * ((R / 2 ^ k) ^ (d - ξ / 2) + (N : ℝ) ^ (-c) + R / 2 ^ k))
    (fun k hk => (hsh k hk).2.2.2)
    ((N : ℝ) * (K * (R / 2 ^ indgIdx g N R) ^ (3 - α))) hY
  unfold microSubcriticalError
  rw [hpt_eq]
  set a := min (η / 2) (min (d - ξ / 2) 1) with ha
  have hA0 : 0 < (1 - 1 / (2 : ℝ) ^ (η / 2))⁻¹ := indg_geomConst_pos (by positivity)
  have hB0 : 0 < (1 - 1 / (2 : ℝ) ^ (d - ξ / 2))⁻¹ := indg_geomConst_pos (by linarith)
  have hD0 : 0 < (1 - 1 / (2 : ℝ))⁻¹ := by norm_num
  have hRa : R ^ (η / 2) ≤ R ^ a := Real.rpow_le_rpow_of_exponent_ge hR hR1 (min_le_left _ _)
  have hRb : R ^ (d - ξ / 2) ≤ R ^ a :=
    Real.rpow_le_rpow_of_exponent_ge hR hR1 ((min_le_right _ _).trans (min_le_left _ _))
  have hRc : R ≤ R ^ a := by
    have h1 : a ≤ (1 : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
    have := Real.rpow_le_rpow_of_exponent_ge hR hR1 h1
    rwa [Real.rpow_one] at this
  -- the sup-norm part
  have hsup : configSupNorm ((indgP T α χ f Φ Λ ξ η g R0 N R) s) ≤
      2 * (1 - 1 / (2 : ℝ) ^ (η / 2))⁻¹ * R ^ a := by
    rw [indgP_pos ⟨hN, hR, hRR0⟩]
    show configSupNorm (fun Z : Config N => ∑ k ∈ Finset.range (indgIdx g N R),
      indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k) s Z) ≤ _
    have hg := indg_geom_bound (η / 2) (by positivity) R hR.le (indgIdx g N R)
    refine (indg_supNorm_sum (indgIdx g N R)
      (fun k Z => indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k) s Z)
      (fun k => 2 * (R / 2 ^ k) ^ (η / 2)) (fun k hk Z => (hsh k hk).1 Z)).trans ?_
    rw [← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_right hRa hA0.le]
  -- the L¹ part
  have hsumx : ∑ k ∈ Finset.range (indgIdx g N R), (R / 2 ^ k) ^ (d - ξ / 2) ≤
      R ^ (d - ξ / 2) * (1 - 1 / (2 : ℝ) ^ (d - ξ / 2))⁻¹ :=
    indg_geom_bound (d - ξ / 2) (by linarith) R hR.le (indgIdx g N R)
  have hsumz : ∑ k ∈ Finset.range (indgIdx g N R), R / 2 ^ k ≤ R * (1 - 1 / (2 : ℝ))⁻¹ := by
    have := indg_geom_bound 1 one_pos R hR.le (indgIdx g N R)
    simpa only [Real.rpow_one] using this
  have hE : (∑ k ∈ Finset.range (indgIdx g N R),
      C * ((R / 2 ^ k) ^ (d - ξ / 2) + (N : ℝ) ^ (-c) + R / 2 ^ k)) =
      C * ∑ k ∈ Finset.range (indgIdx g N R), (R / 2 ^ k) ^ (d - ξ / 2) +
        C * ∑ k ∈ Finset.range (indgIdx g N R), R / 2 ^ k +
        (indgIdx g N R : ℝ) * (C * (N : ℝ) ^ (-c)) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h1g : 0 ≤ 1 + 2 * g * Real.log N := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hg.le) hlog0
    linarith
  have hEx : 0 ≤ (1 + 2 * g * Real.log N) * (N : ℝ) ^ (-c) :=
    mul_nonneg h1g (Real.rpow_nonneg hN0.le _)
  have hEy : 0 ≤ K * (N : ℝ) ^ (-(g * (3 - α) - 1)) :=
    mul_nonneg hK0 (Real.rpow_nonneg hN0.le _)
  have hyz : 0 ≤ 3 - α := by linarith
  have htail : (N : ℝ) * (K * (R / 2 ^ indgIdx g N R) ^ (3 - α)) ≤
      K * (N : ℝ) ^ (-(g * (3 - α) - 1)) :=
    indg_tail_pow hN0 hK0 (div_nonneg hR.le (by positivity)) hmem hyz
  have hCx : C * ∑ k ∈ Finset.range (indgIdx g N R), (R / 2 ^ k) ^ (d - ξ / 2) ≤
      C * (R ^ a * (1 - 1 / (2 : ℝ) ^ (d - ξ / 2))⁻¹) :=
    mul_le_mul_of_nonneg_left (hsumx.trans (mul_le_mul_of_nonneg_right hRb hB0.le)) hC
  have hCz : C * ∑ k ∈ Finset.range (indgIdx g N R), R / 2 ^ k ≤ C * (R ^ a * (1 - 1 / (2 : ℝ))⁻¹) :=
    mul_le_mul_of_nonneg_left (hsumz.trans (mul_le_mul_of_nonneg_right hRc hD0.le)) hC
  have hn' : (indgIdx g N R : ℝ) * (C * (N : ℝ) ^ (-c)) ≤
      (1 + 2 * g * Real.log N) * (C * (N : ℝ) ^ (-c)) :=
    mul_le_mul_of_nonneg_right hnle (mul_nonneg hC (Real.rpow_nonneg hN0.le _))
  have hCE1 : 0 ≤ C * ((1 + 2 * g * Real.log N) * (N : ℝ) ^ (-c)) := mul_nonneg hC hEx
  have hCE2 : 0 ≤ C * (K * (N : ℝ) ^ (-(g * (3 - α) - 1))) := mul_nonneg hC hEy
  refine (add_le_add hsup hL1).trans ?_
  rw [hE]
  nlinarith [hCx, hCz, hn', htail, hCE1, hCE2, hEx, hEy, hC]

end RieszChaos.ProofsB
