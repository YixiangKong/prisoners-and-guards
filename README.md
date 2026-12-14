# Second-player wins and opening geometry in Prisoners and Guards

**Yixiang Kong** · [Paper](paper/main.pdf) · [中文稿](paper/chinese.pdf) · [Lean theorem](lean/Prisoners.lean)

Howard, Ionascu and Woolbright [asked in Section 6](https://cs.uwaterloo.ca/journals/JIS/VOL12/Ionascu/ionascu.pdf#page=16) whether Red can always secure a win or a tie on the four-by-four board. Blue can force a win after every opening. Blue also wins the five-by-five game. The margin is the final number of red prisoners minus the number of blue prisoners.

| Side | Maximum population | Game value | Possible scores under margin-optimal play (Red, Blue) |
| --- | ---: | ---: | --- |
| 4 | 9 | −2 | (3, 5) |
| 5 | 15 | −1 | (5, 6), (6, 7), (7, 8) |

On side five, Blue must remove the opening prisoner. A winning reply places two blue prisoners on any two previously empty cells of the middle row, middle column or four corners. This is a set of thirteen cells. There are 66 winning pairs if the first move belongs to the set and 78 otherwise.

## What is proved in Lean

[PG.counterexample](lean/Prisoners.lean) proves capacity nine, Blue's forced win, Red's inability to force a draw, and the exact value −2 before and after every legal Red opening. The formal model has a terminal clause and explicit existential and universal move clauses. It does not assume a fixed number of turns. The strategy witnesses are checked by the kernel. The proof imports only the Lean standard library and local modules.

[PG.Five.capacity](lean/Prisoners/Half.lean) proves capacity fifteen. [PG.Five.end11, end13 and end15](lean/Prisoners/Five.lean) check the three five-board records for move legality, terminal status and scores. The five-board minimax value, opening classification and full set of optimal lengths are computational results. The general board-size arguments are mathematical proofs in the paper.

With Lean 4.33.0 and Lake available, run the following in the repository root.

```sh
cd lean
lake build
lake env leanchecker --verbose Prisoners
```

The checker replays nine modules. See [the formal proof guide](lean/README.md) for the theorem statements and proof structure.

## Reproduce the computational results

From the repository root, the two short checks require only standard Python. Keep assertions enabled.

```sh
python compute/short.py
python compute/run.py
```

To recompute all results from the rules and compare every five-board score, use a 64-bit Python 3.12 environment with several GiB of available memory.

```sh
python -m pip install -r compute/requirements.txt
python compute/run.py --full
```

The two independent programs agree on 889,569 and 2,728,167,747 labelled states respectively, including unreachable colourings. The full run also checks the strategic objectives and the two counting algorithms through side ten. See [the computation guide](compute/README.md).

## Rebuild the papers

The two self-contained TeX files use the same nine vector figures. In the `paper` directory, run each command twice. The English version uses pdfLaTeX and the Chinese version uses XeLaTeX with Fandol fonts.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
xelatex -no-shell-escape -halt-on-error chinese.tex
```

The figures are already supplied. To regenerate them, install ReportLab 4.4.9 and run `python diagrams.py` from the same directory. Python is unnecessary for typesetting.

## 中文说明

四阶反例及精确博弈值已通过 Lean 内核检验。五阶形式化内容包括容量和三条终局棋谱。五阶全局最优性由两套精确程序计算。更大棋盘的可达局面计数已完成至十阶，六阶及以上的胜负未由这些计数确定。

原始问题见 Howard、Ionascu 和 Woolbright 发表在 *Journal of Integer Sequences* 的[原文第 6 节](https://cs.uwaterloo.ca/journals/JIS/VOL12/Ionascu/ionascu.pdf#page=16)。正式稿第 9 页保留作者声明。
