# 全域距離條件下的確定性直接取整

設有 \(m\ge 2\) 個設施與至少一個顧客，\(y\) 是任一可行自然 LP 開設向量。令 \(F=\sum_i f_i y_i\)，\(C\) 是每位顧客從最近設施取得一單位 \(y\) 質量的總成本。非負費用與連線成本均為有理數。令 \(\rho\) 為 \(\rho=1+2e^{-\rho}\) 的根。以下證明僅使用連線成本的非負性。

**命題。** 若 \(\sum_j\max_i d_{ij}\le 3C\)，則一個確定性有理演算法返回非空設施集合，其總成本至多為 \((\rho-1/(10m))(F+C)\)。特別地，每位顧客若有自己的下界 \(\ell_j\)，使 \(\ell_j\le d_{ij}\le 3\ell_j\)，便滿足條件。對 LP 最優開設向量使用命題即可得到相對於 LP 的保證。\(m=1\) 時直接取唯一設施；無顧客時取空集合。

**有理參數。** 選有理 \(\gamma\) 滿足

\[
\rho-\frac{1}{5m}\le\gamma\le\rho-\frac{1}{10m}.
\]

程式以有理二分和 Taylor 餘項夾住 \(\rho\)，在內部選二進分數。設 \(p_i=\min\{1,\gamma y_i\}\) 與 \(d_m=(1-\gamma/m)^m\)。可行性給 \(\sum_i y_i\ge1\)，且 \(\gamma>1\)。如有飽和項，\(\sum_i p_i\ge1\)；否則 \(\sum_i p_i=\gamma\sum_i y_i\ge1\)。

**閾值積分。** 記 \(M_j=\max_i d_{ij}\)，\(A_j(t)=\{i:d_{ij}\le t\}\)，\(q_j(t)=\min\{1,\sum_{i\in A_j(t)}y_i\}\)。最近一單位的成本滿足 \(C=\sum_j\int_0^{M_j}(1-q_j(t))\,dt\)。使用可精確計算的多線性函數

\[
L(v)=\sum_i f_i v_i+
\sum_j\int_0^{M_j}\prod_{i\in A_j(t)}(1-v_i)\,dt .
\]

如 \(A_j(t)\) 有 \(p_i=1\) 的設施，對應乘積等於零。其餘情形，以 \(1\) 補足 \(m\) 個因子，算術幾何平均與凸函數的弦線界給

\[
\begin{aligned}
\prod_{i\in A_j(t)}(1-p_i)
&\le \left(1-\frac{\gamma q_j(t)}{m}\right)^m\\
&\le 1-q_j(t)+q_j(t)d_m .
\end{aligned}
\]

第一式用了 \(\gamma\sum_{i\in A_j(t)} y_i=\sum_{i\in A_j(t)}p_i\le m\)，而 \(q_j(t)\) 至多為該開設質量。由 \(1<\gamma<m\)，凸性涵蓋整個單位區間。積分並加上設施費得到

\[
L(p)\le\gamma F+(1-d_m)C+d_m\sum_jM_j .
\]

**成對移動。** 任取兩個嚴格分數座標，將 \((v_i,v_h)\) 改為 \((v_i+\theta,v_h-\theta)\)。每個乘積的二次項係數為非正數，故 \(L\) 在可行線段上是凹函數。選 \(L\) 較小的一端，至少多一個整數座標，且總質量保持不變。若最後還有一個分數座標，先前保存的質量至少為一，故其他座標中已有整數一。最後一座標的目標為仿射函數，同樣取小的一端。所得設施集合 \(S\) 非空，且 \(F(S)+C(S)=L(\mathbf{1}_S)\le L(p)\)。所有積分都只是至多 \(m+1\) 個有理區間的加總。權重與成本的分母全由輸入和 \(\gamma\) 組成。有理移動至多 \(m\) 次，位元長度與運算次數皆為輸入長度的多項式。

**有限設施餘量。** 當 \(m\ge2\)，有 \(\gamma>1.36\)。利用 \(\log(1-t)\le-t-t^2/2\)，得

\[
\begin{aligned}
d_m&\le\exp\!\left(-\gamma-\frac{\gamma^2}{2m}\right)
\le\exp\!\left(-\rho-\frac{0.7}{m}\right),\\
1+2d_m&\le\rho-(\rho-1)\left(1-e^{-0.7/m}\right)
\le\rho-\frac{0.46\cdot0.35}{m}
<\rho-\frac{1}{10m}.
\end{aligned}
\]

最後一步用 \(1-e^{-t}\ge t/2\) 於 \(0\le t\le1\)。在命題條件下，代理上界至多為 \(\gamma F+(1+2d_m)C\)，證畢。

**更小的實體距離上限。** 所有起始時在 \(0\) 或 \(1\) 的座標都保持不變。可將 \(M_j\) 換為

\[
U_j=\min\left\{\max_{i:p_i>0}d_{ij},\ \min_{i:p_i=1}d_{ij}\right\},
\]

其中空集合的最小值為 \(+\infty\)。每個最終非空集合都包含於正支撐中並保留飽和座標，故其實際連線距離至多為 \(U_j\)。截斷積分後得到 \(L(p)\le\gamma F+(1-d_m)C^{\mathrm{cap}}+d_m\sum_j U_j\)，其中 \(C^{\mathrm{cap}}=\sum_j\int_0^{U_j}(1-q_j(t))\,dt\le C\)。因此 \(\sum_j U_j\le3C\) 也足夠。程式亦直接核對實際有理代理，某些未通過總量條件的實例仍可取得逐例證書。

**文獻依據。** Guha 與 Khuller 的困難實例與雙距離特例均早於本推導。成對移動採 Ageev 與 Sviridenko 的 pipage rounding。這份推導給出上述可直接測試的總量條件和有限 \(m\) 係數，未查明二者的首次出處。 [Guha 與 Khuller](https://doi.org/10.1006/jagm.1998.0993)、[Ageev 與 Sviridenko](https://doi.org/10.1023/B:JOCO.0000038913.96607.c2)
