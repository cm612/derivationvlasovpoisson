module
public import ChaosF.Section7.Proofs.CurProjectionSum
public import RepulsiveChaos.Likelihood.PrimitiveProof

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter Classical RepulsiveChaos
open scoped ENNReal

/-- The full projection estimate for any reference paths, with a fine force
specified by continuity, boundedness, oddness, support and Coulomb majorant. -/
theorem cur_projection_paths {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b H : ℝ} (hab : a ≤ b) (hh : b-a ≤ H)
    (hwin : Icc a b ⊆ paddedWindow T pad) (N : ℕ) (Z : Config N) (S : Finset (Fin N))
    (q : ℝ) (hq : 0 ≤ q) (K : Pos → Pos) (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ x, ‖K x‖ ≤ M)
    (R B : ℝ) (hR : 0 < R) (hB : 0 ≤ B) (hsupp : ∀ x, R ≤ ‖x‖ → K x=0)
    (hdec : ∀ x, x ≠ 0 → ‖K x‖ ≤ B/‖x‖^2) :
    |(∫ t in a..b,q*pairSum S (centredScore f K t) (fun i=>φ t a (Z i))) -
      ∑ i∈S,∑ j∈S.filter (fun j=>i<j),q*∫ t in a..b,
        inner ℝ (K ((φ t a (Z i)).1-(φ t a (Z j)).1)) (score f t (φ t a (Z i))-score f t (φ t a (Z j)))| ≤
      q*(N:ℝ)^2*((2 * |C| * (2*Real.pi*B*(|C| * (∫ v : Pos,Real.exp (-(c*‖v‖))))))*R^2)*H := by
  let D₀ := 2*Real.pi*B*(|C| * (∫ v : Pos,Real.exp (-(c*‖v‖))))
  let A₀ := 2 * |C| * D₀
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hA₀ : 0 ≤ A₀ := by positivity
  have hwa := hwin (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
  let U := fun i j t => centredScore f K t (φ t a (Z i)) (φ t a (Z j))
  let V := fun i j t => inner ℝ (K ((φ t a (Z i)).1-(φ t a (Z j)).1))
    (score f t (φ t a (Z i))-score f t (φ t a (Z j)))
  have hUc (i j : Fin N) : ContinuousOn (U i j) (Icc a b) :=
    (tp_G_continuousOn hf hKc hKodd hM hM0 hφ hwa (Z i) (Z j)).mono hwin
  have hpath (i : Fin N) : ContinuousOn (fun t => φ t a (Z i)) (Icc a b) := by
    intro t ht
    exact (hφ.deriv a hwa t (hwin ht) _).continuousAt.continuousWithinAt
  have hscore (i : Fin N) : ContinuousOn (fun t => score f t (φ t a (Z i))) (Icc a b) :=
    (tp_score_continuousOn hf).comp (continuousOn_id.prodMk (hpath i)) (fun t ht => ⟨hwin ht,Set.mem_univ _⟩)
  have hVc (i j : Fin N) : ContinuousOn (V i j) (Icc a b) := by
    unfold V
    exact (hKc.comp_continuousOn ((hpath i).fst.sub (hpath j).fst)).inner ((hscore i).sub (hscore j))
  have hUV (i j : Fin N) (t : ℝ) (ht : t ∈ Icc a b) : |U i j t - V i j t| ≤ A₀*R^2 := by
    have hforce (x : Pos) : ‖forceMean K f t x‖ ≤ D₀*R^2 :=
      cur_forceMean_bound hf (hwin ht) K hKc hKodd M hM R B hR hB hsupp hdec x
    have hs (z : Phase) : ‖score f t z‖ ≤ |C| :=
      (score_E_bounds hf (hwin ht) z).1.trans (le_abs_self _)
    have hp (z : Phase) : |inner ℝ (score f t z) (forceMean K f t z.1)| ≤ |C| *(D₀*R^2) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hs z) (hforce _) (norm_nonneg _) (abs_nonneg _))
    unfold U V
    rw [centred_eq hf (hwin ht) K hKc.measurable hKodd M hM]
    rw [pairScore,real_inner_comm (K _) _]
    have he : ∀ (d e g : ℝ), d-e-g-d= -(e+g) := by intros; ring
    rw [he,abs_neg]
    exact (abs_add_le _ _).trans (by dsimp [A₀]; linarith [hp (φ t a (Z i)),hp (φ t a (Z j))])
  exact cur_projection_integral S a b q H (A₀*R^2) hab hh hq (by positivity) U V hUc hVc hUV

/-- The projection budget uses only the explicit exponent margin; no
logarithmic velocity restrictions are necessary. -/
theorem cur_projection_scale (A : ℝ) (hA : 0 ≤ A) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ H : ℝ, 0 ≤ H →
      charge N * (N:ℝ)^2*(A*scRho N^2)*H ≤ (N:ℝ)^(-(1/20):ℝ)*(likelihoodScale N*H) := by
  have ht : Filter.Tendsto (fun N : ℕ => (N:ℝ)^(1/20:ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/20:ℝ))).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀,hN₀⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop A)
  refine ⟨N₀,fun N hN h2 H hH => ?_⟩
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hscale := cur_rho_small N h2
  have hpow : (N:ℝ)^(1/20:ℝ) ≤ (N:ℝ)^(-(1/20):ℝ)*likelihoodScale N := by
    unfold likelihoodScale
    rw [← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hc : charge N * (N:ℝ)^2*(A*scRho N^2)*H = ((N:ℝ)*scRho N^2)*A*H := by
    unfold charge
    field_simp
  rw [hc]
  calc
    _ ≤ 1*A*H := by gcongr
    _ ≤ (N:ℝ)^(1/20:ℝ)*H := by simpa using mul_le_mul_of_nonneg_right (hN₀ N hN) hH
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow hH

end ChaosF.Proofs
