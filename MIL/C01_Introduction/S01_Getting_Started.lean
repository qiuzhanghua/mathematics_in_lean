module
import MIL.Common

def MyEven (x : ℕ) : Prop :=
  ∃ k, x = 2 * k

#check MyEven

/-!
`#eval` 只能算「有计算内容」的东西（`Nat`、`Bool`、`String`、`List` …）。
`MyEven 4` 是个 `Prop`（命题），要让 `#eval` 把它算成 `true`/`false`，
Lean 需要一个 `Decidable` 实例。这里的存在量词 `∃ k, x = 2 * k` 是**无界**的
（`k` 可以任意大），Lean 没法自动判定，于是报

```
error: failed to synthesize
  Decidable (MyEven 4)
```

有两条路：自己给个判定过程，或者干脆用证明。
-/

/-- 给 `MyEven` 一个可判定性：它等价于 `x % 2 = 0`，而后者 Lean 能算。 -/
instance (x : ℕ) : Decidable (MyEven x) :=
  decidable_of_iff (x % 2 = 0) (by
    constructor
    · intro h
      exact ⟨x / 2, by omega⟩
    · rintro ⟨k, rfl⟩
      omega)

#eval MyEven 4 -- true
#eval MyEven 5 -- false

-- 有了 `Decidable` 实例，`decide` 也能用了
example : MyEven 4 := by decide

-- 或者直接给见证（witness）：`4 = 2 * 2`
example : MyEven 4 := ⟨2, rfl⟩

-- 反过来证「不是」
example : ¬ MyEven 5 := by
  rintro ⟨k, hk⟩
  omega


def Identity (α : Type) (x : α) : α := x

#check Identity Nat
