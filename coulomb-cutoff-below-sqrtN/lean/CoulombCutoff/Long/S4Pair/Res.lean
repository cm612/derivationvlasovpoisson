module

public import CoulombCutoff.Long.S4Pair.Defs

/-!
# rev3 §4.1: the residual identity `eq:res` (node B.4.1)

Realises `eq:res` (rev3 L1093-1101): along the shifted dynamics `e_i = ∑_{k≠i} C_{ik} + R^*_i`,
`R^* = D_v d e - D_x d d`, with `e_i = \dot{ṽ}_i - E_t(x_i)`, `C = Y + A`; "Translating the
integral in `eq:d` gives `D_0 d_{ik} = -K^m(x_i - x_k)/N + A_{ik}`. Since `ẋ_i = ṽ_i - d_i`,
differentiating `eq:inverse` yields `eq:res`".

Lean form: a path statement with the §3 objects (`d_{ik} = dPair`, `A_{ik} = aPair`,
`d_i = velocityShift`). `Z(s) = Φ_s Z₀` is a trajectory of the particle flow of `K_ε`; `Z̃(s)` is
a path of new variables that solves `eq:inverse` with cutoff one, `x̃_i = x_i`,
`ṽ_i = v_i + d_i(Z̃)`, for `s` near `t` (this is `Z̃(s) = tl(s, Z(s))` for the map of §3 where the
auxiliary cutoff of `eq:inverse` is one near `t`, L1012-1013). The conclusion is `ResidualEq` at
`(t, Z̃(t))` for `e_i = eVelPath`. The transport identity is the §3 claim `dPair_transport` (B.3.3).
Differs from the paper: differentiability of `d_{ik}` at the points of the path and of `Z̃` at `t`
are explicit hypotheses (the paper: "all derivatives can be taken almost everywhere", L1509);
`N ≥ 2` for `E_t(x_i)/(N-1)`.

Main declarations: `ResStatement`, `ei_decomposition`.
-/

@[expose] public section

namespace CoulombCutoff


/-- First component of a differentiable phase-space path. -/
theorem res_hasDerivAt_fst {φ : ℝ → Phase} {d : Phase} {t : ℝ} (h : HasDerivAt φ d t) :
    HasDerivAt (fun s => (φ s).1) d.1 t :=
  (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t h

/-- Second component of a differentiable phase-space path. -/
theorem res_hasDerivAt_snd {φ : ℝ → Phase} {d : Phase} {t : ℝ} (h : HasDerivAt φ d t) :
    HasDerivAt (fun s => (φ s).2) d.2 t :=
  (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t h

/-! ### Slices of a jointly differentiable function -/

/-- Partial derivative in the velocity of the first phase point is the full derivative applied to
the corresponding direction. -/
theorem res_slice_v1 (F : ℝ × Phase × Phase → Pos) (t : ℝ) (x v : Pos) (z' : Phase)
    (hF : DifferentiableAt ℝ F (t, (x, v), z')) (w : Pos) :
    fderiv ℝ (fun u : Pos => F (t, (x, u), z')) v w =
      fderiv ℝ F (t, (x, v), z') (0, (0, w), 0) := by
  have hι : HasFDerivAt (fun u : Pos => (t, ((x, u), z')))
      ((0 : Pos →L[ℝ] ℝ).prod
        (((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)).prod 0)) v :=
    (hasFDerivAt_const t v).prodMk
      (((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)).prodMk (hasFDerivAt_const z' v))
  have := (hF.hasFDerivAt.comp v hι).fderiv
  rw [show (fun u : Pos => F (t, (x, u), z')) = F ∘ (fun u : Pos => (t, ((x, u), z'))) from rfl,
    this]
  simp

/-- Partial derivative in the velocity of the second phase point. -/
theorem res_slice_v2 (F : ℝ × Phase × Phase → Pos) (t : ℝ) (z : Phase) (x v : Pos)
    (hF : DifferentiableAt ℝ F (t, z, (x, v))) (w : Pos) :
    fderiv ℝ (fun u : Pos => F (t, z, (x, u))) v w =
      fderiv ℝ F (t, z, (x, v)) (0, 0, (0, w)) := by
  have hι : HasFDerivAt (fun u : Pos => (t, (z, (x, u))))
      ((0 : Pos →L[ℝ] ℝ).prod
        ((0 : Pos →L[ℝ] Phase).prod
          ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)))) v :=
    (hasFDerivAt_const t v).prodMk
      ((hasFDerivAt_const z v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)))
  have := (hF.hasFDerivAt.comp v hι).fderiv
  rw [show (fun u : Pos => F (t, z, (x, u))) = F ∘ (fun u : Pos => (t, (z, (x, u)))) from rfl,
    this]
  simp

/-- Partial derivative in the position of the first phase point. -/
theorem res_slice_x1 (F : ℝ × Phase × Phase → Pos) (t : ℝ) (x v : Pos) (z' : Phase)
    (hF : DifferentiableAt ℝ F (t, (x, v), z')) (w : Pos) :
    fderiv ℝ (fun u : Pos => F (t, (u, v), z')) x w =
      fderiv ℝ F (t, (x, v), z') (0, (w, 0), 0) := by
  have hι : HasFDerivAt (fun u : Pos => (t, ((u, v), z')))
      ((0 : Pos →L[ℝ] ℝ).prod
        (((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)).prod 0)) x :=
    (hasFDerivAt_const t x).prodMk
      (((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)).prodMk (hasFDerivAt_const z' x))
  have := (hF.hasFDerivAt.comp x hι).fderiv
  rw [show (fun u : Pos => F (t, (u, v), z')) = F ∘ (fun u : Pos => (t, ((u, v), z'))) from rfl,
    this]
  simp

/-- Partial derivative in the position of the second phase point. -/
theorem res_slice_x2 (F : ℝ × Phase × Phase → Pos) (t : ℝ) (z : Phase) (x v : Pos)
    (hF : DifferentiableAt ℝ F (t, z, (x, v))) (w : Pos) :
    fderiv ℝ (fun u : Pos => F (t, z, (u, v))) x w =
      fderiv ℝ F (t, z, (x, v)) (0, 0, (w, 0)) := by
  have hι : HasFDerivAt (fun u : Pos => (t, (z, (u, v))))
      ((0 : Pos →L[ℝ] ℝ).prod
        ((0 : Pos →L[ℝ] Phase).prod
          ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)))) x :=
    (hasFDerivAt_const t x).prodMk
      ((hasFDerivAt_const z x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)))
  have := (hF.hasFDerivAt.comp x hι).fderiv
  rw [show (fun u : Pos => F (t, z, (u, v))) = F ∘ (fun u : Pos => (t, (z, (u, v)))) from rfl,
    this]
  simp

/-- **`eq:res`** (rev3 L1093-1101; B.4.1); see the module docstring. -/
def ResStatement : Prop :=
  ∀ (e : PairEnv) (N : ℕ), 2 ≤ N → IsClassicalVPSolution e.ω e.f →
  IsVlasovCharacteristic e.ω e.f e.φ → IsCutoffProfile e.χ → ∀ C₀ : ℝ,
  IsCutoffKernel e.ω (cutoffScale e.β N) C₀ e.Kε →
  ∀ Φ : ℝ → Config N → Config N, IsParticleFlow e.Kε Φ → ∀ Z₀ : Config N,
  ∀ Zt : ℝ → Config N, ∀ t : ℝ,
    (∀ᶠ s in nhds t, ∀ i, (Zt s i).1 = (Φ s Z₀ i).1 ∧
      (Zt s i).2 = (Φ s Z₀ i).2 + e.dRow N s (Zt s) i) →
    DifferentiableAt ℝ Zt t →
    (∀ i k, i ≠ k → DifferentiableAt ℝ (fun p : ℝ × Phase × Phase => e.dik N p.1 p.2.1 p.2.2)
      (t, Zt t i, Zt t k)) →
      e.ResidualEq N t (Zt t) (fun i => e.eVelPath Zt t i)

/-- rev3 `eq:res` (L1093-1101; B.4.1). Route: differentiate `eq:inverse` along the path, the
chain rule, and `dPair_transport` (B.3.3). -/
theorem ei_decomposition : ResStatement := by
  intro e N hN hsol hchar hprof C₀ hK Φ hΦ Z₀ Zt t hev hZt hdiff i
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hm : 0 < mLong e.β e.κ N :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNpos _) _
  set F : ℝ × Phase × Phase → Pos := fun p => e.dik N p.1 p.2.1 p.2.2 with hFdef
  -- derivatives of the components of the paths
  have hZi : ∀ j, HasDerivAt (fun s => Zt s j) (deriv (fun s => Zt s j) t) t := fun j =>
    ((differentiableAt_pi.1 hZt) j).hasDerivAt
  have hΦi : ∀ j, HasDerivAt (fun s => Φ s Z₀ j)
      ((Φ t Z₀ j).2, particleForce e.Kε (Φ t Z₀) j) t := fun j =>
    hasDerivAt_pi.1 (hΦ.deriv Z₀ t) j
  have hev_t : ∀ j, (Zt t j).1 = (Φ t Z₀ j).1 ∧
      (Zt t j).2 = (Φ t Z₀ j).2 + e.dRow N t (Zt t) j := fun j => (hev.self_of_nhds) j
  have hpos : ∀ j, HasDerivAt (fun s => (Zt s j).1) (Φ t Z₀ j).2 t := fun j => by
    have h1 := res_hasDerivAt_fst (hΦi j)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs using (hs j).1
  have hZ1 : ∀ j, (deriv (fun s => Zt s j) t).1 = (Zt t j).2 - e.dRow N t (Zt t) j := fun j => by
    have := (res_hasDerivAt_fst (hZi j)).unique (hpos j)
    rw [this, (hev_t j).2]; abel
  have hZ2 : ∀ j, (deriv (fun s => Zt s j) t).2 =
      selfField e.ω e.f t (Zt t j).1 + e.eVelPath Zt t j := fun j => by
    have := (res_hasDerivAt_snd (hZi j)).deriv
    rw [PairEnv.eVelPath, ← this]; abel
  -- the path derivative of `d_i`
  have hP : ∀ k, HasDerivAt (fun s => (s, Zt s i, Zt s k))
      (1, deriv (fun s => Zt s i) t, deriv (fun s => Zt s k) t) t := fun k =>
    (hasDerivAt_id t).prodMk ((hZi i).prodMk (hZi k))
  have hG : ∀ k ∈ Finset.univ.erase i, HasDerivAt (fun s => e.dik N s (Zt s i) (Zt s k))
      (fderiv ℝ F (t, Zt t i, Zt t k)
        (1, deriv (fun s => Zt s i) t, deriv (fun s => Zt s k) t)) t := fun k hk => by
    have := (hdiff i k (Finset.ne_of_mem_erase hk).symm).hasFDerivAt.comp_hasDerivAt t (hP k)
    exact this
  have hD := HasDerivAt.fun_sum hG
  -- transport identity
  have htr : ∀ k ∈ Finset.univ.erase i, fderiv ℝ F (t, Zt t i, Zt t k)
      (1, ((Zt t i).2, selfField e.ω e.f t (Zt t i).1),
        ((Zt t k).2, selfField e.ω e.f t (Zt t k).1)) =
      -((N : ℝ)⁻¹ • e.Kmid N ((Zt t i).1 - (Zt t k).1)) + e.Aik N t (Zt t i) (Zt t k) := by
    intro k hk
    have hT := dPair_transport hprof e.g hsol hchar hK N hm t (Zt t i) (Zt t k)
    have hc : ∀ z : Phase, HasDerivAt (fun h => e.φ (t + h) t z)
        (z.2, selfField e.ω e.f t z.1) 0 := fun z => by
      have h0 : HasDerivAt (fun r => e.φ r t z) (z.2, selfField e.ω e.f t z.1) (t + 0) := by
        rw [add_zero]
        simpa [hchar.self] using hchar.deriv t z t
      exact h0.comp_const_add t 0
    have hQ : HasDerivAt (fun h : ℝ => (t + h, e.φ (t + h) t (Zt t i), e.φ (t + h) t (Zt t k)))
        (1, ((Zt t i).2, selfField e.ω e.f t (Zt t i).1),
          ((Zt t k).2, selfField e.ω e.f t (Zt t k).1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add t).prodMk ((hc _).prodMk (hc _))
    have hFd := hdiff i k (Finset.ne_of_mem_erase hk).symm
    have hF0 : HasFDerivAt F (fderiv ℝ F (t, Zt t i, Zt t k))
        (t + 0, e.φ (t + 0) t (Zt t i), e.φ (t + 0) t (Zt t k)) := by
      rw [add_zero, hchar.self, hchar.self]; exact hFd.hasFDerivAt
    have h1 := hF0.comp_hasDerivAt 0 hQ
    exact h1.unique hT
  -- decomposition of each summand of the path derivative of `d_i`
  have hdec : ∀ k ∈ Finset.univ.erase i, fderiv ℝ F (t, Zt t i, Zt t k)
      (1, deriv (fun s => Zt s i) t, deriv (fun s => Zt s k) t) =
      (-((N : ℝ)⁻¹ • e.Kmid N ((Zt t i).1 - (Zt t k).1)) + e.Aik N t (Zt t i) (Zt t k)) +
      (fderiv ℝ (fun v : Pos => e.dik N t ((Zt t i).1, v) (Zt t k)) (Zt t i).2
          (e.eVelPath Zt t i) +
        fderiv ℝ (fun v : Pos => e.dik N t (Zt t i) ((Zt t k).1, v)) (Zt t k).2
          (e.eVelPath Zt t k) -
        fderiv ℝ (fun x : Pos => e.dik N t (x, (Zt t i).2) (Zt t k)) (Zt t i).1
          (e.dRow N t (Zt t) i) -
        fderiv ℝ (fun x : Pos => e.dik N t (Zt t i) (x, (Zt t k).2)) (Zt t k).1
          (e.dRow N t (Zt t) k)) := by
    intro k hk
    have hFd : DifferentiableAt ℝ F (t, ((Zt t i).1, (Zt t i).2), Zt t k) :=
      hdiff i k (Finset.ne_of_mem_erase hk).symm
    have hFd2 : DifferentiableAt ℝ F (t, Zt t i, ((Zt t k).1, (Zt t k).2)) :=
      hdiff i k (Finset.ne_of_mem_erase hk).symm
    have hvec : ((1 : ℝ), deriv (fun s => Zt s i) t, deriv (fun s => Zt s k) t) =
        (1, ((Zt t i).2, selfField e.ω e.f t (Zt t i).1),
          ((Zt t k).2, selfField e.ω e.f t (Zt t k).1)) +
        (((0 : ℝ), ((-e.dRow N t (Zt t) i, (0 : Pos)), (0 : Phase))) +
          ((0 : ℝ), (((0 : Pos), e.eVelPath Zt t i), (0 : Phase))) +
          ((0 : ℝ), ((0 : Phase), (-e.dRow N t (Zt t) k, (0 : Pos)))) +
          ((0 : ℝ), ((0 : Phase), ((0 : Pos), e.eVelPath Zt t k)))) := by
      refine Prod.ext (by simp) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
      · simp [hZ1]; abel
      · simp [hZ2]
      · simp [hZ1]; abel
      · simp [hZ2]
    have h1 := res_slice_x1 F t (Zt t i).1 (Zt t i).2 (Zt t k) hFd (e.dRow N t (Zt t) i)
    have h2 := res_slice_v1 F t (Zt t i).1 (Zt t i).2 (Zt t k) hFd (e.eVelPath Zt t i)
    have h3 := res_slice_x2 F t (Zt t i) (Zt t k).1 (Zt t k).2 hFd2 (e.dRow N t (Zt t) k)
    have h4 := res_slice_v2 F t (Zt t i) (Zt t k).1 (Zt t k).2 hFd2 (e.eVelPath Zt t k)
    have hneg1 : fderiv ℝ F (t, Zt t i, Zt t k) ((0 : ℝ), ((-e.dRow N t (Zt t) i, (0 : Pos)),
        (0 : Phase))) = -fderiv ℝ F (t, Zt t i, Zt t k) ((0 : ℝ), ((e.dRow N t (Zt t) i,
        (0 : Pos)), (0 : Phase))) := by
      rw [← map_neg]; congr 1; simp
    have hneg2 : fderiv ℝ F (t, Zt t i, Zt t k) ((0 : ℝ), ((0 : Phase),
        (-e.dRow N t (Zt t) k, (0 : Pos)))) = -fderiv ℝ F (t, Zt t i, Zt t k) ((0 : ℝ),
        ((0 : Phase), (e.dRow N t (Zt t) k, (0 : Pos)))) := by
      rw [← map_neg]; congr 1; simp
    rw [hvec, map_add, htr k hk, map_add, map_add, map_add, hneg1, hneg2]
    change _ = _ + (fderiv ℝ (fun u : Pos => F (t, ((Zt t i).1, u), Zt t k)) (Zt t i).2 _ + _ -
      _ - _)
    rw [h1, h2, h3, h4]
    abel
  -- the velocity equation
  have hvel : deriv (fun s => (Zt s i).2) t = particleForce e.Kε (Φ t Z₀) i +
      ∑ k ∈ Finset.univ.erase i, fderiv ℝ F (t, Zt t i, Zt t k)
        (1, deriv (fun s => Zt s i) t, deriv (fun s => Zt s k) t) := by
    have h1 : HasDerivAt (fun s => (Φ s Z₀ i).2 + e.dRow N s (Zt s) i)
        (particleForce e.Kε (Φ t Z₀) i + ∑ k ∈ Finset.univ.erase i,
          fderiv ℝ F (t, Zt t i, Zt t k)
            (1, deriv (fun s => Zt s i) t, deriv (fun s => Zt s k) t)) t :=
      (res_hasDerivAt_snd (hΦi i)).add hD
    refine ((h1.congr_of_eventuallyEq ?_)).deriv
    filter_upwards [hev] with s hs using (hs i).2
  have hsame : particleForce e.Kε (Φ t Z₀) i = particleForce e.Kε (Zt t) i := by
    unfold particleForce
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hev_t i).1, (hev_t k).1]
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp [Nat.cast_sub (by omega : 1 ≤ N)]
  have hev_i : e.eVelPath Zt t i = particleForce e.Kε (Zt t) i +
      ∑ k ∈ Finset.univ.erase i,
        ((-((N : ℝ)⁻¹ • e.Kmid N ((Zt t i).1 - (Zt t k).1)) + e.Aik N t (Zt t i) (Zt t k)) +
        (fderiv ℝ (fun v : Pos => e.dik N t ((Zt t i).1, v) (Zt t k)) (Zt t i).2
            (e.eVelPath Zt t i) +
          fderiv ℝ (fun v : Pos => e.dik N t (Zt t i) ((Zt t k).1, v)) (Zt t k).2
            (e.eVelPath Zt t k) -
          fderiv ℝ (fun x : Pos => e.dik N t (x, (Zt t i).2) (Zt t k)) (Zt t i).1
            (e.dRow N t (Zt t) i) -
          fderiv ℝ (fun x : Pos => e.dik N t (Zt t i) (x, (Zt t k).2)) (Zt t k).1
            (e.dRow N t (Zt t) k))) - selfField e.ω e.f t (Zt t i).1 := by
    conv_lhs => rw [PairEnv.eVelPath, hvel, Finset.sum_congr rfl hdec, hsame]
  show e.eVelPath Zt t i = _
  rw [hev_i]
  unfold PairEnv.Rstar PairEnv.Cik PairEnv.Yik particleForce
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, smul_sub, ← Finset.smul_sum]
  rw [← Nat.cast_smul_eq_nsmul ℝ, hcard, smul_smul, mul_inv_cancel₀ hN1, one_smul]
  abel

end CoulombCutoff
