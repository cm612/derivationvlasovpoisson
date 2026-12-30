module
public import ChaosF.Section7.Proofs.CurProjectionSum
public import ChaosF.Gen.KernelTime
public import ChaosF.Section7.Proofs.CurForceDens
public import ChaosF.Gen.VelMeanR2
public import RepulsiveChaos.Likelihood.PrimitiveProof

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter Classical RepulsiveChaos
open scoped ENNReal

/-- The full projection estimate for any reference paths and any velocity field `s` with the bounds `VelData`.
The centred kernel is `centredS s f K`; the projection of the pair kernel is
`projS z = <s z, forceMean> - velMean` and its mean `projMeanS` does not vanish for a general `s`; both are bounded
by `(|Cs| D0 + W0) R^2` (`fd_cur_forceMean_bound`, `vmr_velMean_norm_le`). -/
theorem cur_projection_paths {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos}
    (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b H : ℝ} (hab : a ≤ b) (hh : b-a ≤ H)
    (hwin : Icc a b ⊆ paddedWindow T pad) (N : ℕ) (Z : Config N) (S : Finset (Fin N))
    (q : ℝ) (hq : 0 ≤ q) (K : Pos → Pos) (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ x, ‖K x‖ ≤ M)
    (R B : ℝ) (hR : 0 < R) (hB : 0 ≤ B) (hsupp : ∀ x, R ≤ ‖x‖ → K x=0)
    (hdec : ∀ x, x ≠ 0 → ‖K x‖ ≤ B/‖x‖^2) :
    |(∫ t in a..b,q*pairSum S (centredS s f K t) (fun i=>φ t a (Z i))) -
      ∑ i∈S,∑ j∈S.filter (fun j=>i<j),q*∫ t in a..b,
        inner ℝ (K ((φ t a (Z i)).1-(φ t a (Z j)).1)) (s t (φ t a (Z i))-s t (φ t a (Z j)))| ≤
      q*(N:ℝ)^2*(3*(|Cs| *(2*Real.pi*B*(|C| *(∫ v : Pos,Real.exp (-(c*‖v‖))))) +
        16*Real.pi*(C*Cs*(∫ v : Pos,Real.exp (-(c*‖v‖))))*B)*R^2)*H := by
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℝ, D₀ = 2*Real.pi*B*(|C| *(∫ v : Pos,Real.exp (-(c*‖v‖)))) := ⟨_, rfl⟩
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℝ, W₀ = 16*Real.pi*(C*Cs*(∫ v : Pos,Real.exp (-(c*‖v‖))))*B := ⟨_, rfl⟩
  have hI0 : 0 ≤ ∫ v : Pos, Real.exp (-(c*‖v‖)) := integral_nonneg fun _ => (Real.exp_pos _).le
  have hC : 0 ≤ C := hf.C_pos.le
  have hwa := hwin (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
  have hCs : 0 ≤ Cs := hs.C_nonneg (hwin (show a ∈ Icc a b from ⟨le_rfl,hab⟩))
  have hD0 : 0 ≤ D₀ := by rw [hD₀]; exact mul_nonneg (mul_nonneg (by positivity) hB) (mul_nonneg (abs_nonneg _) hI0)
  have hW0 : 0 ≤ W₀ := by rw [hW₀]; exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hC hCs) hI0)) hB
  have hA : 0 ≤ 3*(|Cs| *D₀+W₀)*R^2 :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (abs_nonneg _) hD0) hW0)) (sq_nonneg R)
  let U := fun i j t => centredS s f K t (φ t a (Z i)) (φ t a (Z j))
  let V := fun i j t => inner ℝ (K ((φ t a (Z i)).1-(φ t a (Z j)).1)) (s t (φ t a (Z i))-s t (φ t a (Z j)))
  have hUc (i j : Fin N) : ContinuousOn (U i j) (Icc a b) :=
    (gen_G_continuousOn hf hs hKc hKodd hM hM0 hφ hwa (Z i) (Z j)).mono hwin
  have hpath (i : Fin N) : ContinuousOn (fun t => φ t a (Z i)) (Icc a b) :=
    ContinuousOn.comp (g := fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2)
      (f := fun u : ℝ => (u, a, Z i)) hφ.joint_continuous (Continuous.continuousOn (by fun_prop))
      (fun u hu => ⟨hwin hu, hwa, mem_univ _⟩)
  have hscore (i : Fin N) : ContinuousOn (fun t => s t (φ t a (Z i))) (Icc a b) :=
    (hs.cont).comp (continuousOn_id.prodMk (hpath i)) (fun t ht => ⟨hwin ht,Set.mem_univ _⟩)
  have hVc (i j : Fin N) : ContinuousOn (V i j) (Icc a b) := by
    unfold V
    exact (hKc.comp_continuousOn ((hpath i).fst.sub (hpath j).fst)).inner ((hscore i).sub (hscore j))
  have hUV (i j : Fin N) (t : ℝ) (ht : t ∈ Icc a b) : |U i j t - V i j t| ≤ 3*(|Cs| *D₀+W₀)*R^2 := by
    have hwt := hwin ht
    have hforce (x : Pos) : ‖forceMean K f t x‖ ≤ D₀*R^2 := by
      rw [hD₀]; exact fd_cur_forceMean_bound hf hwt K hKc hKodd M hM R B hR hB hsupp hdec x
    have hvel (x : Pos) : ‖velMean s f K t x‖ ≤ W₀*R^2 := by
      rw [hW₀]; exact vmr_velMean_norm_le hf hs hwt K hKc hKodd M hM B R hB hR hsupp hdec x
    have hsz (z : Phase) : ‖s t z‖ ≤ |Cs| := (hs.norm_le hwt z).trans (le_abs_self _)
    have hpz (z : Phase) : ‖projS s f K t z‖ ≤ (|Cs| *D₀+W₀)*R^2 := by
      rw [gen_projS_eq hf hs hwt K hKc.measurable M hM z]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖inner ℝ (s t z) (forceMean K f t z.1)‖ ≤ |Cs| * (D₀*R^2) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul (hsz z) (hforce z.1) (norm_nonneg _) (abs_nonneg _))
      have h2 := hvel z.1
      linarith [show (|Cs| *D₀+W₀)*R^2 = |Cs| *(D₀*R^2) + W₀*R^2 by ring]
    have hpm : ‖projMeanS s f K t‖ ≤ (|Cs| *D₀+W₀)*R^2 := by
      haveI := gen_markLaw_prob hf hwt
      have h := norm_integral_le_of_norm_le_const (μ := markLaw f t) (C := (|Cs| *D₀+W₀)*R^2)
        (Filter.Eventually.of_forall fun z => hpz z)
      simpa [projMeanS] using h
    have hVp : V i j t = pairS s K t (φ t a (Z i)) (φ t a (Z j)) := by
      unfold V pairS
      exact real_inner_comm _ _
    have hid : U i j t - V i j t = -projS s f K t (φ t a (Z i)) - projS s f K t (φ t a (Z j))
        + projMeanS s f K t := by
      unfold U
      rw [gen_centred_eq_pieces s f K hKodd, hVp]
      ring
    rw [hid]
    have h1 := abs_le.1 (by simpa [Real.norm_eq_abs] using hpz (φ t a (Z i)))
    have h2 := abs_le.1 (by simpa [Real.norm_eq_abs] using hpz (φ t a (Z j)))
    have h3 := abs_le.1 (by simpa [Real.norm_eq_abs] using hpm)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have key := cur_projection_integral S a b q H (3*(|Cs| *D₀+W₀)*R^2) hab hh hq hA U V hUc hVc hUV
  rw [hD₀, hW₀] at key
  exact key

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
