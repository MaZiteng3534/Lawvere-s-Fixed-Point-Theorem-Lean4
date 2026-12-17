<p align="center">
  <img src="./assets/readme/banner.png" width="100%" alt="LFPT —— 用 Lean 4 与 Mathlib 形式化 Lawvere 不动点定理">
</p>

<div align="center">

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-4D6BFE?style=flat-square)](./lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-6A5ACD?style=flat-square)](./lakefile.toml)
[![Lean Action CI](https://github.com/MaZiteng3534/Lawvere-s-Fixed-Point-Theorem-Lean4/actions/workflows/lean_action_ci.yml/badge.svg?branch=master)](https://github.com/MaZiteng3534/Lawvere-s-Fixed-Point-Theorem-Lean4/actions/workflows/lean_action_ci.yml)
[![License](https://img.shields.io/badge/License-Not%20specified-lightgrey?style=flat-square)](#10-license)

</div>

---

## 1. 它是什么

LFPT 是一个使用 Lean 4 和 Mathlib 的形式化仓库：在具有二元乘积与终对象的范畴中，证明 Lawvere 不动点定理，并给出点满射不可能存在无不动点自同态的推论。

- 核心代码集中在 [LFPT.lean](./LFPT.lean)，共 47 行：2 个定义、2 个定理，不需要阅读多个模块。
- 定理接受任意自同态 `t : Y ⟶ Y`，只要 `ev` 与 `g` 满足点满射条件，就构造出 `y : ⊤_ C ⟶ Y` 并证明 `y ≫ t = y`。
- `no_weaklyPointSurjective` 直接复用主定理：若 `t` 没有固定点，则在同一组前提下推出 `False`。
- 项目锁定 Lean `4.36.0` 与 Mathlib `v4.36.0`；版本、构建入口和定理签名都可以在仓库内核对。

## 2. 定理陈述

下面的签名来自 [LFPT.lean](./LFPT.lean#L16-L19)。`hg` 是点满射条件：对每个 `f : A ⟶ Y`，都存在 `x : ⊤_ C ⟶ A`，使得所有 `a : ⊤_ C ⟶ A` 都满足 `prod.lift (x ≫ g) a ≫ ev = a ≫ f`。

```lean
theorem lawvere_fixed_point (ev : P ⨯ A ⟶ Y) (g : A ⟶ P)
    (hg : ∀ f : A ⟶ Y, ∃ x : ⊤_ C ⟶ A,
      ∀ a : ⊤_ C ⟶ A, prod.lift (x ≫ g) a ≫ ev = a ≫ f)
    (t : Y ⟶ Y) : ∃ y : ⊤_ C ⟶ Y, y ≫ t = y
```

证明上下文中需要 `[Category.{v} C]`、`[HasBinaryProducts C]` 与 `[HasTerminal C]`；`A`、`Y`、`P` 是 `C` 中的对象，范畴类型与态射类型的宇宙层级由 `u`、`v` 分别表示。

## 3. 证明路径

![LFPT 证明过程图：从对角线构造到不动点](./assets/readme/flow.png)

| 步骤 | Lean 中的动作 | 结果 |
|---|---|---|
| 1. 设定目标 | 任取 `t : Y ⟶ Y` | 要找一个从终对象出发的 `y`，使 `y ≫ t = y` |
| 2. 代入点满射 | 对 `diag A ≫ graph ev g ≫ t : A ⟶ Y` 使用 `hg` | 得到见证点 `x : ⊤_ C ⟶ A` 及等式 `hx` |
| 3. 构造候选点 | 令 `y := prod.lift (x ≫ g) x ≫ ev` | 得到一个从终对象到 `Y` 的态射 |
| 4. 化简后复合 | 用 `prod.hom_ext`、`simp` 与 `Category.assoc` 建立 `hδ`、`hG` 和 `hkey` | 得到 `y ≫ t = x ≫ (diag A ≫ graph ev g ≫ t)` |
| 5. 收束证明 | 把 `hkey` 与 `hx x` 的对称形式拼接 | 得到 `y ≫ t = y` |

其中两组构造在 [LFPT.lean](./LFPT.lean#L11-L14) 中定义：

| 名称 | Lean 定义 | 含义 |
|---|---|---|
| `diag` | `prod.lift (𝟙 X) (𝟙 X)` | 把 `X` 对角地送入 `X ⨯ X` |
| `graph` | `prod.lift (prod.fst ≫ g) prod.snd ≫ ev` | 把 `A ⨯ A` 经 `g`、`ev` 送入 `Y` |

`no_weaklyPointSurjective` 则先由 `lawvere_fixed_point` 得到不动点 `y`，再用 `ht y hy` 与假设 `∀ y, y ≫ t ≠ y` 推出 `False`。

## 4. 快速开始

### 4.1 前置条件

| 要求 | 说明 |
|---|---|
| Lean 工具链 | `leanprover/lean4:v4.36.0`，由 [lean-toolchain](./lean-toolchain) 指定 |
| Lake | 随 Lean 4 安装，`lakefile.toml` 定义默认目标 `LFPT` |
| 网络 | 首次获取依赖和 Mathlib 缓存时需要访问 GitHub 与 Mathlib 缓存 |
| 已有依赖 | 若本地已有 `.lake/packages`，可直接使用已有缓存；目录不入 Git 版本控制 |

推荐先安装 [elan](https://leanprover.github.io/elan/)，在仓库根目录执行 `lake` 时会自动选用 `lean-toolchain` 指定的版本。

### 4.2 获取仓库并构建

```bash
git clone https://github.com/MaZiteng3534/Lawvere-s-Fixed-Point-Theorem-Lean4.git
cd Lawvere-s-Fixed-Point-Theorem-Lean4
lake exe cache get
lake build
```

在本次改写所用的 Windows 环境中，已安装的工具链与依赖直接通过了 `lake build`：退出码为 0，共执行 18,252 个作业。构建期间出现一条 Mathlib 的模块系统提醒（建议在文件开头加入 `module`），不影响当前目标生成。

### 4.3 在 Lean 文件中核对定理

构建完成后，可在引入该库的 Lean 文件中检查两个公开定理：

```lean
import LFPT

#check @CategoryTheory.Lawvere.lawvere_fixed_point
#check @CategoryTheory.Lawvere.no_weaklyPointSurjective
```

## 5. 核心 API 与命令

| 名称 | 类别 | 作用 |
|---|---|---|
| `CategoryTheory.Lawvere.diag` | 定义 | 对角态射 `X ⟶ X ⨯ X` |
| `CategoryTheory.Lawvere.graph` | 定义 | 由 `ev`、`g` 构造 `A ⨯ A ⟶ Y` |
| `CategoryTheory.Lawvere.lawvere_fixed_point` | 定理 | 在点满射条件下给出任意 `t : Y ⟶ Y` 的固定点 |
| `CategoryTheory.Lawvere.no_weaklyPointSurjective` | 定理 | 若 `t` 无固定点，则与点满射条件矛盾 |
| `lake exe cache get` | 命令 | 下载与当前依赖匹配的 Mathlib 预构建缓存 |
| `lake build` | 命令 | 构建默认目标 `LFPT`，也是本地验证入口 |

## 6. 配置与目录

| 文件 / 目录 | 作用 |
|---|---|
| [LFPT.lean](./LFPT.lean) | 核心形式化：包含 `diag`、`graph`、`lawvere_fixed_point` 与 `no_weaklyPointSurjective` |
| [lakefile.toml](./lakefile.toml) | 声明包名 `LFPT`、默认目标、Lean 选项及 Mathlib `v4.36.0` 依赖 |
| [lake-manifest.json](./lake-manifest.json) | 锁定 Mathlib 及传递依赖的 Git 提交，供 Lake 复现依赖树 |
| [lean-toolchain](./lean-toolchain) | 固定 Lean 版本为 `leanprover/lean4:v4.36.0` |
| [README.md](./README.md) | 项目说明、定理概览、构建方式和证明路径 |
| [banner.png](./assets/readme/banner.png) | 1200 × 600 项目首图 |
| [flow.png](./assets/readme/flow.png) | 1200 × 1148 证明过程图 |
| [lean_action_ci.yml](./.github/workflows/lean_action_ci.yml) | push、pull request 或手动触发时运行 `lean-action` 与 `docgen-action` |
| [update.yml](./.github/workflows/update.yml) | 仅手动触发的 Mathlib 依赖更新流程 |
| [create-release.yml](./.github/workflows/create-release.yml) | 当 `lean-toolchain` 在 `main` 或 `master` 上变更时运行发布标签流程 |

```text
LFPT/
├── LFPT.lean
├── lakefile.toml
├── lake-manifest.json
├── lean-toolchain
├── README.md
├── assets/readme/
│   ├── banner.png
│   └── flow.png
└── .github/workflows/
    ├── create-release.yml
    ├── lean_action_ci.yml
    └── update.yml
```

## 7. 设计取舍

- **单文件承载全部定义与证明。** [LFPT.lean](./LFPT.lean) 仅 47 行，主证明直接写成 `obtain`、`refine` 与 `calc`，适合对照定理陈述逐行阅读，也便于在课程或讨论中单独检查。代价是它直接 `import Mathlib`，没有拆分最小导入，完整构建会受 Mathlib 编译规模影响。
- **用一般范畴表述，而不限定为集合或类型。** 定理只依赖 `HasBinaryProducts`、`HasTerminal` 与态射复合，因此 `hg` 的量化对象是所有从终对象出发的广义元素；证明中专门用 `prod.hom_ext` 验证乘积态射相等。
- **把否定形式保留为独立推论。** `no_weaklyPointSurjective` 不重复对角线论证，而是调用 `lawvere_fixed_point` 后直接与无不动点假设冲突，主定理与反证用法之间的依赖关系保持明确。
- **依赖版本可复现。** [lakefile.toml](./lakefile.toml) 固定 Mathlib 的标签，[lake-manifest.json](./lake-manifest.json) 进一步记录每个依赖的提交；[lean-toolchain](./lean-toolchain) 固定编译器版本，避免不同环境解释同一份证明时出现版本漂移。

## 8. 验证与持续集成

| 检查项 | 工作方式 |
|---|---|
| 本地构建 | 在仓库根目录执行 `lake build`，构建默认目标 `LFPT` |
| 推送 / PR 检查 | [lean_action_ci.yml](./.github/workflows/lean_action_ci.yml) 在 `push`、`pull_request` 与 `workflow_dispatch` 时运行 `leanprover/lean-action@v1`，随后执行 `leanprover-community/docgen-action@v1` |
| 依赖更新 | [update.yml](./.github/workflows/update.yml) 使用 `workflow_dispatch`，发现新版本后按配置创建 PR 或 issue |
| 发布标签 | [create-release.yml](./.github/workflows/create-release.yml) 监听 `main` / `master` 上 `lean-toolchain` 的变更并调用 `leanprover-community/lean-release-tag@v1` |

`lake build` 的实际退出码和输出是判断本次修改是否破坏形式化的依据；CI 工作流是否在远程通过，可在仓库的 Actions 页面查看。

## 9. 常见问题

**构建提示应在文件开头加入 `module`，需要修改吗？** 当前项目没有启用模块系统，这条提醒来自 Lean 对整体导入 Mathlib 的建议；本次实测中构建仍以退出码 0 完成。若后续改为模块系统，应作为独立改动重新验证全部声明。

**为什么不直接固定 Mathlib 的短提交号？** [lakefile.toml](./lakefile.toml) 使用标签 `v4.36.0` 便于人工识别，[lake-manifest.json](./lake-manifest.json) 中已有对应提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，二者共同提供版本信息。

**`lake exe cache get` 失败还能构建吗？** 可以继续尝试 `lake build`，但需要本地能够编译 Mathlib；该命令只是获取缓存，不是形式化本身的逻辑前提。

## 10. License

本仓库当前**没有附带 LICENSE 文件**，因此未明确授予复制、修改或再分发许可。若需复用代码，请先联系仓库维护者确认授权。
