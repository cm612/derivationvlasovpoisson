module
public import ThermalChaos.Partition.Split
public import ThermalChaos.Infra.GreenDefs
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Setting.GeometryProofs
public import ThermalChaos.Stop.Shared.Path

/-! Gate E2b, ST-7.  Plan lemma `R_lipschitz_positions`: `|R(X) - R(Y)| ≤ C N² Σ_i d(X_i, Y_i)`.
Route: `split_kernel` (ambient Lipschitz constant `C N²` of `hKernel`), periodicity of `hKernel` on the torus,
the Lipschitz bound with the torus distance (infimum over lattice translates), subadditivity of the distance
on differences, and the maximum over rows. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set

theorem lattice_eq_intVec {k : Pos} (hk : k ∈ lattice) : ∃ m : Fin 3 → ℤ, k = intVec m := by
  choose n hn using hk
  refine ⟨n, ?_⟩
  ext i
  simp [intVec, hn]

theorem intVec_add (m m' : Fin 3 → ℤ) : intVec m + intVec m' = intVec (m + m') := by
  ext i
  simp [intVec]

theorem intVec_mem_lattice (m : Fin 3 → ℤ) : intVec m ∈ lattice :=
  fun i => ⟨m i, by simp [intVec]⟩

theorem lattice_add {k k' : Pos} (hk : k ∈ lattice) (hk' : k' ∈ lattice) : k + k' ∈ lattice := by
  intro i
  obtain ⟨n, hn⟩ := hk i
  obtain ⟨n', hn'⟩ := hk' i
  exact ⟨n + n', by simp [hn, hn']⟩

theorem lattice_sub {k k' : Pos} (hk : k ∈ lattice) (hk' : k' ∈ lattice) : k - k' ∈ lattice := by
  intro i
  obtain ⟨n, hn⟩ := hk i
  obtain ⟨n', hn'⟩ := hk' i
  exact ⟨n - n', by simp [hn, hn']⟩

theorem torus_dist_eq_sInf (x y : Pos) :
    distance .torus x y = sInf {r : ℝ | ∃ k ∈ lattice, r = ‖x - y + k‖} :=
  (GreenProofs.geometry_facts_proof).2.2.2.2.2.2.1 x y

theorem distance_eq_diff_zero (g : Geometry) (u v : Pos) : distance g u v = distance g (u - v) 0 := by
  cases g with
  | trap w => unfold distance; simp
  | torus => rw [torus_dist_eq_sInf, torus_dist_eq_sInf]; simp

/-- Subadditivity of the torus distance on differences. -/
theorem torus_dist_sub_le (p r : Pos) :
    distance .torus (p - r) 0 ≤ distance .torus p 0 + distance .torus r 0 := by
  rw [torus_dist_eq_sInf, torus_dist_eq_sInf, torus_dist_eq_sInf]
  simp only [sub_zero]
  have hneP : ({r' : ℝ | ∃ k ∈ lattice, r' = ‖p + k‖}).Nonempty :=
    ⟨‖p + 0‖, 0, fun i => ⟨0, by simp⟩, rfl⟩
  have hne : ({r' : ℝ | ∃ k ∈ lattice, r' = ‖r + k‖}).Nonempty :=
    ⟨‖r + 0‖, 0, fun i => ⟨0, by simp⟩, rfl⟩
  have hkey : ∀ k1 ∈ lattice, ∀ k2 ∈ lattice,
      sInf {r' : ℝ | ∃ k ∈ lattice, r' = ‖p - r + k‖} ≤ ‖p + k1‖ + ‖r + k2‖ := by
    intro k1 hk1 k2 hk2
    have hk12 : k1 - k2 ∈ lattice := lattice_sub hk1 hk2
    have h1 : sInf {r' : ℝ | ∃ k ∈ lattice, r' = ‖p - r + k‖} ≤ ‖p - r + (k1 - k2)‖ :=
      csInf_le ⟨0, fun _ ⟨k, _, hk⟩ => hk ▸ norm_nonneg _⟩ ⟨_, hk12, rfl⟩
    have h2 : p - r + (k1 - k2) = (p + k1) - (r + k2) := by abel
    have h3 : ‖(p + k1) - (r + k2)‖ ≤ ‖p + k1‖ + ‖r + k2‖ := norm_sub_le _ _
    rw [h2] at h1
    linarith
  have hA : ∀ k2 ∈ lattice, sInf {r' : ℝ | ∃ k ∈ lattice, r' = ‖p - r + k‖} ≤
      sInf {r' : ℝ | ∃ k ∈ lattice, r' = ‖p + k‖} + ‖r + k2‖ := by
    intro k2 hk2
    have : sInf {r' : ℝ | ∃ k ∈ lattice, r' = ‖p - r + k‖} - ‖r + k2‖ ≤
        sInf {r' : ℝ | ∃ k ∈ lattice, r' = ‖p + k‖} := by
      apply le_csInf hneP
      rintro x ⟨k1, hk1, rfl⟩
      linarith [hkey k1 hk1 k2 hk2]
    linarith
  have hB : sInf {r' : ℝ | ∃ k ∈ lattice, r' = ‖p - r + k‖} -
      sInf {r' : ℝ | ∃ k ∈ lattice, r' = ‖p + k‖} ≤
      sInf {r' : ℝ | ∃ k ∈ lattice, r' = ‖r + k‖} := by
    apply le_csInf hne
    rintro x ⟨k2, hk2, rfl⟩
    linarith [hA k2 hk2]
  linarith

/-- Distance of differences: `d(x-x', y-y') ≤ d(x,y) + d(x',y')`. -/
theorem dist_diff_le (g : Geometry) (x x' y y' : Pos) :
    distance g (x - x') (y - y') ≤ distance g x y + distance g x' y' := by
  cases g with
  | trap w =>
    unfold distance
    have e : (x - x') - (y - y') = (x - y) - (x' - y') := by abel
    rw [e]
    exact norm_sub_le _ _
  | torus =>
    rw [distance_eq_diff_zero .torus (x - x') (y - y')]
    have e : (x - x') - (y - y') = (x - y) - (x' - y') := by abel
    rw [e]
    have e1 := distance_eq_diff_zero .torus x y
    have e2 := distance_eq_diff_zero .torus x' y'
    rw [e1, e2]
    exact torus_dist_sub_le _ _

/-- Periodicity of the torus distance under lattice translation. -/
theorem torus_dist_shift (x : Pos) (m : Fin 3 → ℤ) :
    distance .torus (x + intVec m) 0 = distance .torus x 0 := by
  rw [torus_dist_eq_sInf, torus_dist_eq_sInf]
  simp only [sub_zero]
  congr 1
  ext r
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k + intVec m, lattice_add hk (intVec_mem_lattice m), ?_⟩
    congr 1
    abel
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k - intVec m, lattice_sub hk (intVec_mem_lattice m), ?_⟩
    congr 1
    abel

theorem shortGreen_torus_shift (a : ℝ) (x : Pos) (m : Fin 3 → ℤ) :
    shortGreen .torus a (x + intVec m) = shortGreen .torus a x := by
  unfold shortGreen
  have h : ∀ k : Fin 3 → ℤ, euclidH a (x + intVec m + intVec k) =
      (fun j => euclidH a (x + intVec j)) ((Equiv.addLeft m) k) := by
    intro k
    simp only [Equiv.coe_addLeft, add_assoc, intVec_add]
  simp only [h]
  exact (Equiv.addLeft m).tsum_eq (fun j => euclidH a (x + intVec j))

theorem hKernel_torus_shift (a : ℝ) (N : ℕ) (x : Pos) (m : Fin 3 → ℤ) :
    hKernel .torus a N (x + intVec m) = hKernel .torus a N x := by
  unfold hKernel
  rw [torus_dist_shift x m, shortGreen_torus_shift a x m]
  unfold jKernel
  rw [torus_dist_shift x m]

/-- Lipschitz bound with the distance, from the ambient one and periodicity (torus). -/
theorem lip_dist_torus (f : Pos → ℝ) (K : ℝ) (hK : 0 < K)
    (hL : ∀ x y, |f x - f y| ≤ K * ‖x - y‖)
    (hper : ∀ (x : Pos) (m : Fin 3 → ℤ), f (x + intVec m) = f x) (x y : Pos) :
    |f x - f y| ≤ K * distance .torus x y := by
  rw [torus_dist_eq_sInf]
  have hne : ({r : ℝ | ∃ k ∈ lattice, r = ‖x - y + k‖}).Nonempty :=
    ⟨‖x - y + 0‖, 0, fun i => ⟨0, by simp⟩, rfl⟩
  have key : |f x - f y| / K ≤ sInf {r : ℝ | ∃ k ∈ lattice, r = ‖x - y + k‖} := by
    apply le_csInf hne
    rintro r ⟨k, hk, rfl⟩
    obtain ⟨m, rfl⟩ := lattice_eq_intVec hk
    have h1 := hL x (y - intVec m)
    have h2 : f (y - intVec m) = f y := by
      have := hper (y - intVec m) m
      rw [sub_add_cancel] at this
      exact this.symm
    rw [h2] at h1
    have e : x - (y - intVec m) = x - y + intVec m := by abel
    rw [e] at h1
    rw [div_le_iff₀ hK]
    linarith
  have := mul_le_mul_of_nonneg_left key hK.le
  rwa [mul_div_cancel₀ _ hK.ne'] at this

theorem lip_dist (g : Geometry) (f : Pos → ℝ) (K : ℝ) (hK : 0 < K)
    (hL : ∀ x y, |f x - f y| ≤ K * ‖x - y‖)
    (hper : g = .torus → ∀ (x : Pos) (m : Fin 3 → ℤ), f (x + intVec m) = f x) (x y : Pos) :
    |f x - f y| ≤ K * distance g x y := by
  cases g with
  | trap w => exact hL x y
  | torus => exact lip_dist_torus f K hK hL (hper rfl) x y

theorem distance_nonneg' (g : Geometry) (x y : Pos) : 0 ≤ distance g x y := by
  cases g with
  | trap w => unfold distance; exact norm_nonneg _
  | torus =>
    rw [torus_dist_eq_sInf]
    exact Real.sInf_nonneg (fun r hr => by
      obtain ⟨k, _, rfl⟩ := hr
      exact norm_nonneg _)

theorem abs_iSup_sub_le' {ι : Type*} [Fintype ι] [Nonempty ι] (f h : ι → ℝ) (B : ℝ)
    (hfh : ∀ i, |f i - h i| ≤ B) : |(⨆ i, f i) - (⨆ i, h i)| ≤ B := by
  have hb : ∀ (u v : ι → ℝ) (w : ℝ), (∀ i, u i - v i ≤ w) → (⨆ i, u i) - (⨆ i, v i) ≤ w := by
    intro u v w hw
    have : (⨆ i, u i) ≤ (⨆ i, v i) + w := ciSup_le fun i =>
      by linarith [hw i, le_ciSup (Set.finite_range v).bddAbove i]
    linarith
  have h1 : (⨆ i, f i) - (⨆ i, h i) ≤ B := hb f h B (fun i => (abs_le.1 (hfh i)).2)
  have h2 : (⨆ i, h i) - (⨆ i, f i) ≤ B := hb h f B (fun i => by linarith [(abs_le.1 (hfh i)).1])
  rw [abs_le]
  constructor <;> linarith

theorem R_lipschitz_positions (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ X Y : Fin N → Position g,
        |Rval g a X - Rval g a Y| ≤ C * (N:ℝ)^2 * ∑ i, distance g (X i).val (Y i).val := by
  obtain ⟨C, hC, hsplit⟩ := split_kernel g hg
  refine ⟨2 * C, by positivity, fun a ha ha' => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hsplit a ha ha'
  refine ⟨N₀, fun N hN hN2 X Y => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, hL⟩ := hN₀ N hN hN2
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq : 0 < q N := by unfold q; positivity
  set K := C * (N:ℝ)^2 with hKdef
  have hK : 0 < K := by positivity
  have hperg : g = .torus → ∀ (x : Pos) (m : Fin 3 → ℤ),
      hKernel g a N (x + intVec m) = hKernel g a N x := fun h => by
    subst h
    exact fun x m => hKernel_torus_shift a N x m
  set S := ∑ k, distance g (X k).val (Y k).val with hSdef
  have hd_nonneg : ∀ k, 0 ≤ distance g (X k).val (Y k).val := fun k => distance_nonneg' g _ _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => hd_nonneg k
  have hdle : ∀ k, distance g (X k).val (Y k).val ≤ S := fun k =>
    Finset.single_le_sum (f := fun k => distance g (X k).val (Y k).val) (fun k _ => hd_nonneg k)
      (Finset.mem_univ k)
  have hrow : ∀ i, |rowSum g a X i - rowSum g a Y i| ≤ 2 * K * S := by
    intro i
    unfold rowSum
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hq]
    have hterm : ∀ j ∈ Finset.univ.filter (fun j => j ≠ i),
        |hKernel g a N ((X i).val - (X j).val) - hKernel g a N ((Y i).val - (Y j).val)| ≤ 2 * K * S := by
      intro j _
      have h1 := lip_dist g (hKernel g a N) K hK hL hperg ((X i).val - (X j).val) ((Y i).val - (Y j).val)
      have h2 := dist_diff_le g (X i).val (X j).val (Y i).val (Y j).val
      have h5 : K * distance g ((X i).val - (X j).val) ((Y i).val - (Y j).val) ≤ K * (2 * S) :=
        mul_le_mul_of_nonneg_left (by linarith [hdle i, hdle j]) hK.le
      nlinarith
    have hcard : ((Finset.univ.filter (fun j => j ≠ i)).card : ℝ) ≤ N := by
      have : (Finset.univ.filter (fun j => j ≠ i)).card ≤ N :=
        (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    have hsum : |∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        (hKernel g a N ((X i).val - (X j).val) - hKernel g a N ((Y i).val - (Y j).val))|
        ≤ N * (2 * K * S) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)))
    calc (q N) * |∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (hKernel g a N ((X i).val - (X j).val) - hKernel g a N ((Y i).val - (Y j).val))|
        ≤ (q N) * (N * (2 * K * S)) := mul_le_mul_of_nonneg_left hsum hq.le
      _ = 2 * K * S := by unfold q; field_simp
  have hBi := abs_iSup_sub_le' (fun i => rowSum g a X i) (fun i => rowSum g a Y i) (2 * K * S) hrow
  unfold Rval
  refine hBi.trans (le_of_eq ?_)
  rw [hKdef]
  ring

end ThermalChaos.StopProofs

namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set Filter Topology

theorem distance_self' (g : Geometry) (x : Pos) : distance g x x = 0 := by
  cases g with
  | trap w => unfold distance; simp
  | torus =>
    rw [torus_dist_eq_sInf]
    apply le_antisymm
    · have h := csInf_le (⟨0, fun r hr => by
          obtain ⟨k, _, rfl⟩ := hr
          exact norm_nonneg _⟩ : BddBelow {r : ℝ | ∃ k ∈ lattice, r = ‖x - x + k‖})
        ⟨0, fun i => ⟨0, by simp⟩, rfl⟩
      simpa using h
    · exact Real.sInf_nonneg (fun r hr => by
        obtain ⟨k, _, rfl⟩ := hr
        exact norm_nonneg _)

/-- Continuity of the row maximum along the live flow, from a uniform positions Lipschitz bound `hlip`. -/
theorem R_flow_continuousOn {N : ℕ} (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ)
    (Z : Config g N) (T : ℝ) (hT0 : 0 < T) (hs : survives g s T Z) (K : ℝ)
    (hlip : ∀ X Y : Fin N → Position g,
      |Rval g a X - Rval g a Y| ≤ K * ∑ i, distance g (X i).val (Y i).val) :
    ContinuousOn (fun u => Rval g a (configPos (liveFlow g s u Z))) (Icc 0 T) := by
  have hT := FlowProofs.fb_trajectory_restrict g hg s N Z T hT0 hs
  have hpos_dist : ∀ (i : Fin N) (t : ℝ), ContinuousOn
      (fun u => distance g (configPos (liveFlow g s u Z) i).val (configPos (liveFlow g s t Z) i).val)
      (Icc 0 T) := by
    intro i t
    have hp : ContinuousOn (fun u => ((liveLift g s u Z i).1, (liveLift g s t Z i).1)) (Icc 0 T) :=
      (traj_pos_continuousOn g s (FlowProofs.liftConfig g Z) T (fun t => liveLift g s t Z) hT i).prodMk
        continuousOn_const
    have hc : ContinuousOn (fun u => distance g (liveLift g s u Z i).1 (liveLift g s t Z i).1) (Icc 0 T) :=
      ContinuousOn.comp (g := fun p : Pos × Pos => distance g p.1 p.2)
        (f := fun u => ((liveLift g s u Z i).1, (liveLift g s t Z i).1))
        (dist_continuous_pos g).continuousOn hp (fun _ _ => Set.mem_univ _)
    exact hc.congr (fun u _ => dist_wrap_invariant g _ _)
  intro t ht
  have hsum : Tendsto
      (fun u => ∑ i, distance g (configPos (liveFlow g s u Z) i).val (configPos (liveFlow g s t Z) i).val)
      (𝓝[Icc 0 T] t)
      (𝓝 (∑ i, distance g (configPos (liveFlow g s t Z) i).val (configPos (liveFlow g s t Z) i).val)) :=
    tendsto_finsetSum _ (fun i _ => ((hpos_dist i t) t ht).tendsto)
  have h0 : (∑ i, distance g (configPos (liveFlow g s t Z) i).val (configPos (liveFlow g s t Z) i).val) = 0 := by
    simp [distance_self']
  have hlim : Tendsto (fun u => K * ∑ i, distance g (configPos (liveFlow g s u Z) i).val
      (configPos (liveFlow g s t Z) i).val) (𝓝[Icc 0 T] t) (𝓝 0) := by
    have := hsum.const_mul K
    rw [h0, mul_zero] at this
    exact this
  have hev : ∀ᶠ u in 𝓝[Icc 0 T] t,
      ‖Rval g a (configPos (liveFlow g s u Z)) - Rval g a (configPos (liveFlow g s t Z))‖ ≤
        K * ∑ i, distance g (configPos (liveFlow g s u Z) i).val (configPos (liveFlow g s t Z) i).val :=
    eventually_of_mem self_mem_nhdsWithin (fun u _ => by
      rw [Real.norm_eq_abs]
      exact hlip _ _)
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (eventually_of_mem self_mem_nhdsWithin (fun u _ => norm_nonneg _)) hev hlim)

end ThermalChaos.StopProofs
