import Mathlib

/-!
# 特殊相対論（1+1次元）

光速 c = 1 の単位系で、1+1次元のミンコフスキー時空を扱う。

- `interval_invariant` : ローレンツ変換でミンコフスキー間隔 t² - x² は変わらない
- `time_dilation`      : 速度 v で動く時計の固有時間は t/γ（時間の遅れ）
- `boostR_comp`        : ブーストの合成はラピディティの和（相対論的速度合成則）
-/

namespace SR

/-- 1+1次元の時空点 (t, x)。光速 c = 1 の単位系 -/
structure Event where
  t : ℝ
  x : ℝ

/-- ミンコフスキー間隔 s² = t² - x² -/
def interval (e : Event) : ℝ := e.t ^ 2 - e.x ^ 2

/-- ローレンツ因子 γ = 1/√(1 - v²) -/
noncomputable def gamma (v : ℝ) : ℝ := 1 / Real.sqrt (1 - v ^ 2)

/-- 速度 v のローレンツブースト -/
noncomputable def boost (v : ℝ) (e : Event) : Event :=
  ⟨gamma v * (e.t - v * e.x), gamma v * (e.x - v * e.t)⟩

lemma gamma_sq (v : ℝ) (hv : |v| < 1) : gamma v ^ 2 * (1 - v ^ 2) = 1 := by
  have h : 0 < 1 - v ^ 2 := by
    have : v ^ 2 < 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg v]
    linarith
  have h' : 1 - v ^ 2 ≠ 0 := h.ne'
  unfold gamma
  rw [div_pow, Real.sq_sqrt h.le]
  field_simp

/-- 間隔の不変性：ローレンツ変換で s² は変わらない -/
theorem interval_invariant (v : ℝ) (hv : |v| < 1) (e : Event) :
    interval (boost v e) = interval e := by
  simp only [interval, boost]
  linear_combination (e.t ^ 2 - e.x ^ 2) * gamma_sq v hv

/-- 時間の遅れ：速度 v で動く時計 (x = v t) の固有時間は t/γ -/
theorem time_dilation (v : ℝ) (hv : |v| < 1) (t : ℝ) :
    boost v ⟨t, v * t⟩ = ⟨t / gamma v, 0⟩ := by
  have hγ := gamma_sq v hv
  have hne : gamma v ≠ 0 := by
    rintro h; rw [h] at hγ; simp at hγ
  simp only [boost, Event.mk.injEq]
  constructor
  · field_simp
    linear_combination t * hγ
  · ring

/-- ラピディティ φ によるブースト -/
noncomputable def boostR (φ : ℝ) (e : Event) : Event :=
  ⟨Real.cosh φ * e.t - Real.sinh φ * e.x, Real.cosh φ * e.x - Real.sinh φ * e.t⟩

/-- ブーストの合成 = ラピディティの和（相対論的速度合成則の本質） -/
theorem boostR_comp (a b : ℝ) (e : Event) :
    boostR a (boostR b e) = boostR (a + b) e := by
  simp only [boostR, Real.cosh_add, Real.sinh_add, Event.mk.injEq]
  constructor <;> ring

end SR
